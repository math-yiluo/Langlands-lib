import Langlands.Global.AdelicUnipotentStrongApproximation
import Langlands.Global.FiniteAdelicGL.SplitAtPlaces
import Langlands.GroupScheme.SpecialLinearRootGroups

/-! # Rational matrices for simultaneous local orbital tests -/

noncomputable section
namespace Langlands.KazhdanPatterson
open Global Global.FiniteAdelicGL Matrix.SpecialLinearGroup

universe u
variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

private def diagonalSL : Matrix.SpecialLinearGroup (Fin n) K →* FiniteAdelicGL K n :=
  (Matrix.GeneralLinearGroup.map (algebraMap K (FiniteAdeles K))).comp toGL

private theorem continuous_root {R : Type u} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {i j : Fin n} (hij : i ≠ j) :
    Continuous (fun x : R => toGL (transvection hij x)) := by
  have h : Continuous (fun x : R => (transvection hij x).val) := by
    refine continuous_matrix fun a b => ?_
    simp only [transvection_coe, Matrix.add_apply, Matrix.single_apply]
    split <;> fun_prop
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  change Continuous (fun x : R => ((toGL (transvection hij x))⁻¹).val)
  simp_rw [← map_inv, transvection_inv]
  exact h.comp continuous_neg

private theorem root_mem {i j : Fin n} (hij : i ≠ j) (x : FiniteAdeles K) :
    toGL (transvection hij x) ∈ (diagonalSL K n).range.topologicalClosure := by
  let f : FiniteAdeles K → FiniteAdelicGL K n := fun y => toGL (transvection hij y)
  have hc : IsClosed (f ⁻¹' ((diagonalSL K n).range.topologicalClosure : Set _)) :=
    (diagonalSL K n).range.isClosed_topologicalClosure.preimage (continuous_root n hij)
  refine closure_minimal (s := Set.range (algebraMap K (FiniteAdeles K))) ?_ hc
    (AdelicGroupPoints.denseRange_finiteAdeles_algebraMap K x)
  rintro _ ⟨a,rfl⟩
  apply (diagonalSL K n).range.le_topologicalClosure
  refine ⟨transvection hij a, ?_⟩
  dsimp only [f]
  rw [← GroupScheme.SpecialLinear.Root.map_transvection]
  exact Units.ext rfl

private theorem local_mem (v : FinitePlace K) (g : FiniteLocalGL K n v) (hg : g.val.det = 1) :
    localInclusion K n v g ∈ (diagonalSL K n).range.topologicalClosure := by
  classical
  let S := (diagonalSL K n).range.topologicalClosure.comap
    ((localInclusion K n v).toMonoidHom.comp toGL)
  suffices hs : S = ⊤ by
    have h : (⟨g.val,hg⟩ : Matrix.SpecialLinearGroup (Fin n) (FiniteCompletion K v)) ∈ S :=
      by rw [hs]; trivial
    change localInclusion K n v (toGL ⟨g.val,hg⟩) ∈ (diagonalSL K n).range.topologicalClosure at h
    rwa [show (toGL ⟨g.val,hg⟩) = g from Units.ext rfl] at h
  apply GroupScheme.SpecialLinear.Root.eq_top_of_transvections
  intro i j hij a
  let x : FiniteAdeles K := RestrictedProduct.single (fun w : FinitePlace K =>
    w.adicCompletionIntegers K) v a
  have he : localInclusion K n v (toGL (transvection hij a)) = toGL (transvection hij x) := by
    apply ext_localProjection
    intro w
    have heval : localProjection K n w (toGL (transvection hij x)) =
        toGL (transvection hij (x w)) := by
      apply Units.ext
      apply Matrix.ext
      intro r s
      change ((1 + Matrix.single i j x : Matrix (Fin n) (Fin n) (FiniteAdeles K)) r s) w =
        (1 + Matrix.single i j (x w) : Matrix (Fin n) (Fin n) (FiniteCompletion K w)) r s
      simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
      split <;> split <;> rfl
    rw [heval]
    by_cases hw : w = v
    · subst w
      rw [localProjection_localInclusion, show x v = a from RestrictedProduct.single_eq_same _ _ _]
    · rw [localProjection_localInclusion_of_ne _ _ _ _ hw,
        show x w = 0 from RestrictedProduct.single_eq_of_ne _ _ hw, transvection_coeff_zero, map_one]
  change localInclusion K n v (toGL (transvection hij a)) ∈ (diagonalSL K n).range.topologicalClosure
  exact he.symm ▸ root_mem K n hij x

private theorem supported_product (S : Finset (FinitePlace K))
    (g : ∀ v, FiniteLocalGL K n v) (hg : ∀ v ∈ S, (g v).val.det = 1) :
    ∃ x ∈ (diagonalSL K n).range.topologicalClosure,
      (∀ v ∈ S, localProjection K n v x = g v) ∧ (∀ v ∉ S, localProjection K n v x = 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, Subgroup.one_mem _, by simp, by simp⟩
  | @insert v S hv ih =>
    obtain ⟨x,hx,h₁,h₂⟩ := ih (fun w hw => hg w (Finset.mem_insert_of_mem hw))
    refine ⟨localInclusion K n v (g v) * x, Subgroup.mul_mem _
      (local_mem K n v (g v) (hg v (Finset.mem_insert_self _ _))) hx, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rw [map_mul,localProjection_localInclusion,h₂ _ hv,mul_one]
      · have hne : w ≠ v := fun he => hv (he ▸ hw)
        rw [map_mul,localProjection_localInclusion_of_ne _ _ _ _ hne,one_mul,h₁ _ hw]
    · intro w hw
      obtain ⟨hne,hout⟩ := not_or.mp (mt Finset.mem_insert.mpr hw)
      rw [map_mul,localProjection_localInclusion_of_ne _ _ _ _ hne,one_mul,h₂ _ hout]

/-- Simultaneous approximation at prescribed places by one determinant-one rational matrix,
with integral matrix and inverse at every other finite place. -/
def KPRationalApproximationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) (S : Finset (FinitePlace K))
    (U : ∀ v, Set (FiniteLocalGL K n v)), (∀ v ∈ S, IsOpen (U v)) →
    (∀ v ∈ S, ∃ g ∈ U v, g.val.det = 1) →
    ∃ q : RationalGL K n, q.val.det = 1 ∧
      (∀ v ∈ S, Matrix.GeneralLinearGroup.map (algebraMap K (FiniteCompletion K v)) q ∈ U v) ∧
      ∀ v ∉ S, Matrix.GeneralLinearGroup.map (algebraMap K (FiniteCompletion K v)) q ∈ localIntegral K n v

theorem kpRationalApproximation : KPRationalApproximationStatement.{u} := by
  classical
  intro K _ _ n S U ho hex
  choose! g hU hg using hex
  obtain ⟨x,hx,h₁,h₂⟩ := supported_product K n S g hg
  let e := splitAtPlaces K n (· ∈ S)
  let B := (Set.pi Set.univ (fun v : S => U v)) ×ˢ (awayIntegral K n (· ∈ S) : Set (AwayRestrictedProduct K n (· ∈ S)))
  have hB : IsOpen (e ⁻¹' B) := by
    apply IsOpen.preimage e.continuous
    exact (isOpen_set_pi (Set.finite_univ (α := ↥S)) fun v _ => ho v.val v.property).prod (OpenSubgroup.isOpen _)
  have hxB : x ∈ e ⁻¹' B := by
    constructor
    · intro v _
      change localProjection K n v x ∈ U v
      rw [h₁ _ v.property]
      exact hU _ v.property
    · intro v
      change localProjection K n v x ∈ localIntegral K n v
      rw [h₂ _ v.property]
      exact (localIntegral K n v).one_mem
  obtain ⟨_,hy,⟨q,rfl⟩⟩ := mem_closure_iff.mp hx _ hB hxB
  exact ⟨toGL q,q.property,fun v hv => hy.1 ⟨v,hv⟩ trivial,fun v hv => hy.2 ⟨v,hv⟩⟩

#check KPRationalApproximationStatement
end Langlands.KazhdanPatterson
