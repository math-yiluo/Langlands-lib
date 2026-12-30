import Langlands.Stabilization.Geometric.RegularHeightOrbits
import Langlands.Stabilization.Geometric.LeviProductHecke
import Langlands.Global.FiniteCompletionLocalField
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smooth cutoffs on central height domains before central averaging. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula
open Langlands.Global.AdelicGroupPoints Langlands.AlgebraicGeometry.PointTopology
open Filter Topology
open scoped Classical CategoryTheory.MonObj ValuativeRel ContDiff

universe u
namespace Langlands.Stabilization.Geometric.GeometricTests
open Ordinary.RationalTest OrbitalLift
attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact place_locallyCompact
  partTopology domainTopology GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_locallyCompact

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {j : M.Indices V}

/-- A nonnegative smooth cutoff, equal to one at the chosen point, with compact
support in the prescribed set. No central transformation rule is imposed. -/
structure SmoothCutoff (x : W.Domain V) (U : Set (W.Domain V)) where
  weight : W.Domain V → ℝ
  nonneg : ∀ y, 0 ≤ weight y
  at_point : weight x = 1
  smooth : SmoothOnDomain W V (fun y => (weight y : ℂ))
  compact : HasCompactSupport weight
  supported : tsupport weight ⊆ U

namespace SmoothCutoff

private def onPart (j : M.Indices V) (f : W.domain V j → ℝ) (y : W.Domain V) : ℝ :=
  Pi.single (M := fun i => W.domain V i → ℝ) j f y.1 y.2

private theorem atPart (f : W.domain V j → ℝ) (y : W.domain V j) : onPart j f ⟨j,y⟩ = f y := by
  simp [onPart]

private theorem offPart (f : W.domain V j → ℝ) {k : M.Indices V} (h : k ≠ j) (y : W.domain V k) :
    onPart j f ⟨k,y⟩ = 0 := by simp [onPart,Pi.single_eq_of_ne h]

private theorem positivePart {f : W.domain V j → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∀ y, 0 ≤ onPart j f y := by
  rintro ⟨k,y⟩
  by_cases h : k = j
  · subst k; rw [atPart]; exact hf y
  · rw [offPart f h]

private theorem smoothPart (f : W.domain V j → ℝ)
    (h : ∀ x : W.domain V j, ∃ (I : Type) (_ : Fintype I) (c : I → W.domain V j → ℂ)
      (φ : (I → ℂ) → ℂ), (∀ i, ArchEntry (c i)) ∧ ContDiff ℝ ∞ φ ∧
        ∀ᶠ y in 𝓝 x, (f y : ℂ) = φ (fun i => c i y)) :
    SmoothOnDomain W V (fun y => (onPart j f y : ℂ)) := by
  intro k x
  by_cases he : k = j
  · subst k; simpa only [atPart] using h x
  · exact ⟨Empty,inferInstance,Empty.elim,fun _ => 0,fun i => i.elim,contDiff_const,
      Eventually.of_forall (fun y => by simp [offPart f he])⟩

private def entries (n : ℕ) : Matrix (Fin n) (Fin n) ℂ ≃ₜ (Fin n × Fin n → ℂ) where
  toFun a i := a i.1 i.2
  invFun b i k := b (i,k)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i => continuous_id.matrix_elem i.1 i.2
  continuous_invFun := continuous_matrix fun i k => continuous_apply (i,k)

open scoped Matrix.Norms.Operator in
private theorem archCoordinates (w : InfinitePlace F) (hw : Sum.inl w ∈ V) (j : M.Indices V) :
    let v : V := ⟨Sum.inl w,hw⟩
    let A := (M.localGroup v.val).component (j v)
    ∃ (I : Type) (_ : Fintype I) (c : A.points → I → ℂ), IsEmbedding c ∧
      ∀ i, ArchEntry (fun y : W.domain V j => c (y.val v) i) := by
  let v : V := ⟨Sum.inl w,hw⟩
  let A := (M.localGroup (.inl w)).component (j v)
  let : NontriviallyNormedField (AtPlace F (.inl w)) := infiniteCompletionNontriviallyNormedField w
  have : CompleteSpace (AtPlace F (.inl w)) := inferInstanceAs (CompleteSpace w.Completion)
  obtain ⟨n,ρ,hρ⟩ := affineLinearEmbeddingStatement (AtPlace F (.inl w)) A.G
    A.reductive.isAffineHom inferInstance
  have he : IsEmbedding (fun x : A.points => ((ρ.rationalMatrix x).val :
      Matrix (Fin n) (Fin n) (AtPlace F (.inl w)))) :=
    Units.isOpenEmbedding_val.isEmbedding.comp (ρ.isClosedEmbedding_rationalMatrix hρ).isEmbedding
  have hc := (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding
  refine ⟨Fin n × Fin n,inferInstance,_,(entries n).isEmbedding.comp (hc.matrix_map.comp he),?_⟩
  intro i
  exact ⟨w,hw,1,n,ρ,i.1,i.2,fun y => by rw [one_mul]; rfl⟩

private theorem place (v : V) (x : W.domain V j)
    {U : Set ((M.localGroup v.val).component (j v)).points} (hU : U ∈ 𝓝 (x.val v)) :
    ∃ b : W.Domain V → ℝ, (∀ y, 0 ≤ b y) ∧ b ⟨j,x⟩ = 1 ∧
      SmoothOnDomain W V (fun y => (b y : ℂ)) ∧
      ∀ y : W.domain V j, b ⟨j,y⟩ ≠ 0 → y.val v ∈ U := by
  rcases v with ⟨w | w,hw⟩
  · let v : V := ⟨.inl w,hw⟩
    obtain ⟨I,hI,c,hc,ha⟩ := archCoordinates (W := W) w hw j
    rw [hc.nhds_eq_comap] at hU
    obtain ⟨B,hB,hbu⟩ := mem_comap.mp hU
    obtain ⟨f,hs,_,hd,hf,hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) hB
    let b (y : W.domain V j) := f (c (y.val v))
    refine ⟨onPart j b,positivePart (fun y => (hf (Set.mem_range_self _)).1),
      (atPart b x).trans hx,smoothPart b ?_,?_⟩
    · exact fun y => ⟨I,hI,fun i z => c (z.val v) i,fun t => (f t : ℂ),ha,
        Complex.ofRealCLM.contDiff.comp hd,Eventually.of_forall fun _ => rfl⟩
    · intro y hy
      rw [atPart] at hy
      exact hbu (show c (y.val v) ∈ B from hs (subset_closure hy))
  · let v : V := ⟨.inr w,hw⟩
    let : ValuativeRel (AtPlace F (.inr w)) := FiniteCompletion.valuativeRel w
    let : IsNonarchimedeanLocalField (AtPlace F (.inr w)) := FiniteCompletion.isNonarchimedeanLocalField w
    let : TotallyDisconnectedSpace ((M.localGroup v.val).component (j v)).points :=
      component_disconnected (F := AtPlace F (.inr w)) _
    obtain ⟨O,ho,hopen,hx⟩ := mem_nhds_iff.mp hU
    obtain ⟨B,hB,hb,hbo⟩ := exists_isClopen_mem_of_isOpen hopen hx
    let b (y : W.domain V j) : ℝ := if y.val v ∈ B then 1 else 0
    refine ⟨onPart j b,positivePart (fun y => by unfold b; split <;> simp),
      by rw [atPart]; exact ite_eq_left hb,smoothPart b ?_,?_⟩
    · intro y
      refine ⟨Empty,inferInstance,Empty.elim,fun _ => (b y : ℂ),fun i => i.elim,contDiff_const,?_⟩
      have hc : Continuous (fun z : W.domain V j => z.val v) :=
        (continuous_apply v).comp continuous_subtype_val
      by_cases hy : y.val v ∈ B
      · filter_upwards [(hc.tendsto y).eventually (hB.isOpen.eventually_mem hy)] with z hz
        simp only [b,ite_eq_left hy,ite_eq_left hz]
      · filter_upwards [(hc.tendsto y).eventually (hB.isClosed.isOpen_compl.eventually_mem hy)] with z hz
        simp only [b,ite_eq_right hy,ite_eq_right hz]
    · intro y hy
      rw [atPart] at hy
      exact ho (hbo (by by_contra hn; exact hy (ite_eq_right hn)))

/-- Every neighbourhood in the height domain supports a smooth cutoff. -/
theorem nonempty {p : W.Domain V} {U : Set (W.Domain V)} (hU : U ∈ 𝓝 p) :
    Nonempty (SmoothCutoff p U) := by
  obtain ⟨j,x⟩ := p
  have hn : Sigma.mk (β := fun i => ↥(W.domain V i)) j ⁻¹' U ∈ 𝓝 x :=
    ((continuous_sigmaMk (σ := fun i => ↥(W.domain V i)) (i := j)).tendsto x) hU
  obtain ⟨A,ha,hsub,hA⟩ := LocallyCompactSpace.local_compact_nhds x _ hn
  rw [IsEmbedding.subtypeVal.nhds_eq_comap] at ha
  obtain ⟨D,hd,hdA⟩ := mem_comap.mp ha
  rw [nhds_pi] at hd
  obtain ⟨I,_,T,ht,htd⟩ := Filter.mem_pi.mp hd
  choose b hb hx hs hT using fun v : V => place v x (ht v)
  let e := onPart (W := W) j (fun _ => 1)
  let f (y : W.Domain V) := e y * ∏ v : V, b v y
  have he : SmoothOnDomain W V (fun y => (e y : ℂ)) :=
    smoothPart _ (fun _ => ⟨Empty,inferInstance,Empty.elim,fun _ => (↑(1 : ℝ) : ℂ),
      fun i => i.elim,contDiff_const,Eventually.of_forall fun _ => rfl⟩)
  have hf : SmoothOnDomain W V (fun y => (f y : ℂ)) := by
    have h : (fun y => (f y : ℂ)) =
        (fun y => (e y : ℂ)) * ∏ v : V, (fun y => (b v y : ℂ)) := by
      funext y
      simp only [Pi.mul_apply,Finset.prod_apply,f,Complex.ofReal_mul,Complex.ofReal_prod]
    rw [h]
    refine he.mul (Finset.prod_induction _ (SmoothOnDomain W V)
      (fun _ _ => SmoothOnDomain.mul) ?_ (fun v _ => hs v))
    exact fun _ _ => ⟨Empty,inferInstance,Empty.elim,fun _ => 1,fun i => i.elim,
      contDiff_const,Eventually.of_forall fun _ => rfl⟩
  let C : Set (W.Domain V) := Sigma.mk j '' A
  have hC : IsCompact C := hA.image continuous_sigmaMk
  have hfc : tsupport f ⊆ C := by
    refine closure_minimal ?_ hC.isClosed
    rintro ⟨k,y⟩ (hy : f ⟨k,y⟩ ≠ 0)
    by_cases hj : k = j
    · subst k
      refine ⟨y,hdA (htd ?_),rfl⟩
      intro v _
      apply hT v y
      intro hv
      have hz : ∏ v : V, b v ⟨j,y⟩ = 0 := Finset.prod_eq_zero (Finset.mem_univ v) hv
      exact hy (by simp only [f,hz,mul_zero])
    · exact (hy (by simp only [f,e,offPart _ hj,zero_mul])).elim
  refine ⟨⟨f,fun y => mul_nonneg (positivePart (f := fun _ : W.domain V j => 1)
    (fun _ => zero_le_one) y) (Finset.prod_nonneg fun v _ => hb v y),?_,hf,
    hC.of_isClosed_subset (isClosed_tsupport _) hfc,hfc.trans (Set.image_subset_iff.mpr hsub)⟩⟩
  simp [f,e,atPart,hx]

end SmoothCutoff
end Langlands.Stabilization.Geometric.GeometricTests
