import Langlands.Stabilization.Global.HeckeSphericalTensor
import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.TraceFormula.TwistedDiscrete.LabelOrthogonality

/-! # Pure tensors in the spherical space -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical InnerProductSpace
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Archimedean
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global

universe z t

namespace SphericalTensor

private theorem pairing_one_factor {G E V : Type*} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : G →* (E →L[ℂ] E)) (hir : IsTopologicallyIrreducible ρ)
    (hu : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) (L M : E →L[ℂ] V)
    (h : ∀ g x y, inner ℂ (L (ρ g x)) (M (ρ g y)) = inner ℂ (L x) (M y))
    (u : E) (hn : ‖u‖ = 1) (x y : E) :
    inner ℂ (L x) (M y) = inner ℂ (L u) (M u) * inner ℂ x y := by
  let B := (ContinuousLinearMap.adjoint L).comp M
  have hb (a b : E) : inner ℂ a (B b) = inner ℂ (L a) (M b) :=
    ContinuousLinearMap.adjoint_inner_right L a (M b)
  have hc (g : G) : Commute B (ρ g) := by
    change B * ρ g = ρ g * B
    ext b
    apply ext_inner_left ℂ
    intro a
    have ha : ρ g (ρ g⁻¹ a) = a := by
      change (ρ g * ρ g⁻¹) a = a
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    change inner ℂ a (B (ρ g b)) = inner ℂ a (ρ g (B b))
    rw [← ha, hb, h, hu, hb]
  obtain ⟨c, hc'⟩ := exists_eq_scalar_of_unitary_commute ρ hu hir B hc
  rw [← hb, ← hb, hc']
  simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one hn, mul_one]

variable {A : Type} [Group A] [TopologicalSpace A] {M : HaarData A}
  {Q : Submodule ℂ (A → ℂ)} {R : TestAction.{z} M Q}
  {S : Type} [Fintype S] {H : S → Type} [∀ v, Group (H v)]
  [∀ v, TopologicalSpace (H v)] {N : ∀ v, HaarData (H v)}
  {D : ∀ v, Submodule ℂ (H v → ℂ)} {P : ∀ v, TestAction.{t} (N v) (D v)}
  {i : (∀ v, H v) → A}

private theorem normalized_occurrence (hr : R.PreservesInner)
    (hir : ∀ v, IsTopologicallyIrreducible (P v).π) (hp : ∀ v, (P v).PreservesInner)
    {U : Set A} (h : R.OccursAt P U i) :
    ∃ T : ContinuousMultilinearMap ℂ (fun v => (P v).V) R.V, T ≠ 0 ∧
      (∀ a, R.Fixed U (T a)) ∧ (∀ h a, R.π (i h) (T a) = T (fun v => (P v).π (h v) (a v))) ∧
      ∀ a b, inner ℂ (T a) (T b) = ∏ v, inner ℂ (a v) (b v) := by
  obtain ⟨T, hT, hf, he⟩ := h
  have unit (v : S) : ∃ u : (P v).V, ‖u‖ = 1 := by
    let := (hir v).1
    obtain ⟨x,hx⟩ := exists_ne (0 : (P v).V)
    exact ⟨_, norm_smul_inv_norm (𝕜 := ℂ) hx⟩
  choose u hu using unit
  have coord (v : S) (g : H v) (a : ∀ w, (P w).V) (x : (P v).V) :
      R.π (i (Function.update 1 v g)) (T (Function.update a v x)) =
        T (Function.update a v ((P v).π g x)) := by
    rw [he]
    congr 1
    funext w
    by_cases hw : w = v
    · subst w; simp only [Function.update_self]
    simp only [Function.update_of_ne hw, Pi.one_apply, map_one]
    rfl
  have step (v : S) (a b : ∀ w, (P w).V) :
      inner ℂ (T a) (T b) =
        inner ℂ (T (Function.update a v (u v))) (T (Function.update b v (u v))) *
          inner ℂ (a v) (b v) := by
    have hinv (g : H v) (x y : (P v).V) :
        inner ℂ (T (Function.update a v ((P v).π g x))) (T (Function.update b v ((P v).π g y))) =
        inner ℂ (T (Function.update a v x)) (T (Function.update b v y)) := by
      rw [← coord, ← coord, hr]
    have h' := pairing_one_factor (P v).π (hir v) (hp v) (T.toContinuousLinearMap a v)
      (T.toContinuousLinearMap b v) hinv (u v) (hu v) (a v) (b v)
    change inner ℂ (T (Function.update a v (a v))) (T (Function.update b v (b v))) = _ at h'
    rw [Function.update_eq_self, Function.update_eq_self] at h'
    exact h'
  have prod (s : Finset S) (a b : ∀ v, (P v).V)
      (hab : ∀ v ∉ s, a v = u v ∧ b v = u v) :
      inner ℂ (T a) (T b) = inner ℂ (T u) (T u) * ∏ v ∈ s, inner ℂ (a v) (b v) := by
    induction s using Finset.induction_on generalizing a b with
    | empty =>
      have ha : a = u := funext fun v => (hab v (Finset.notMem_empty v)).1
      have hb : b = u := funext fun v => (hab v (Finset.notMem_empty v)).2
      rw [ha, hb, Finset.prod_empty, mul_one]
    | @insert v s hv ih =>
      rw [step v, ih, Finset.prod_insert hv, mul_assoc, mul_comm _ (inner ℂ (a v) (b v))]
      · congr 2
        apply Finset.prod_congr rfl
        intro w hw
        have hne : w ≠ v := ne_of_mem_of_not_mem hw hv
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
      · intro w hw
        by_cases h' : w = v
        · subst w; simp
        rw [Function.update_of_ne h', Function.update_of_ne h']
        exact hab w (by simp [h', hw])
  have allprod (a b : ∀ v, (P v).V) := prod Finset.univ a b (by simp)
  have hn : T u ≠ 0 := by
    intro hzero
    apply hT
    ext a
    change T a = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [allprod, hzero, inner_zero_left, zero_mul]
  let c := (‖T u‖ : ℂ)⁻¹
  have hc : (‖T u‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hn)
  refine ⟨c • T, smul_ne_zero (inv_ne_zero hc) hT, ?_, ?_, ?_⟩
  · intro a g hg
    change R.π g (c • T a) = c • T a
    rw [map_smul, hf a g hg]
  · intro g a
    change R.π (i g) (c • T a) = c • T _
    rw [map_smul, he]
  · intro a b
    change inner ℂ (c • T a) (c • T b) = _
    rw [inner_smul_left, inner_smul_right, allprod, inner_self_eq_norm_sq_to_K]
    dsimp [c]
    rw [map_inv₀, Complex.conj_ofReal]
    field_simp

private theorem cyclic (hir : IsTopologicallyIrreducible R.π) (x y : R.V) (hy : y ≠ 0)
    (h : ∀ g, inner ℂ x (R.π g y) = 0) : x = 0 := by
  let W : Submodule ℂ R.V :=
    { carrier := {a | ∀ g, inner ℂ x (R.π g a) = 0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb g
        rw [map_add, inner_add_right, ha g, hb g, add_zero]
      smul_mem' := by
        intro c a ha g
        rw [map_smul, inner_smul_right, ha g, mul_zero] }
  have hc : IsClosed (W : Set R.V) := by
    change IsClosed {a | ∀ g, inner ℂ x (R.π g a) = 0}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const.inner (R.π g).continuous)
      continuous_const
  have hi (g : A) (a : R.V) (ha : a ∈ W) : R.π g a ∈ W := by
    intro k
    change inner ℂ x ((R.π k * R.π g) a) = 0
    rw [← map_mul]
    exact ha _
  rcases hir.2 W hc hi with hbot | htop
  · have hy' : y ∈ W := h
    rw [hbot, Submodule.mem_bot] at hy'
    exact (hy hy').elim
  have hx : x ∈ W := htop.symm ▸ Submodule.mem_top
  have h' := hx (1 : A)
  rw [map_one] at h'
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp h'

private theorem away_pairing_zero (hr : R.PreservesInner) {K J : Subgroup A} {c : A → ℂ}
    (hc : HasSphericalCharacter R.algebraic K J c ⊤) (x y : R.V)
    (hx : R.Fixed K x) (hy : R.Fixed K y) (h : inner ℂ x y = 0)
    (g : A) (hg : g ∈ J) (s : Finset A) (hs : IsDoubleCosetTransversal K g s) :
    inner ℂ x (R.π g y) = 0 := by
  have he : ∑ a ∈ s, R.π a y = c g • y := hc g hg s hs y Submodule.mem_top hy
  have ht (a : A) (ha : a ∈ s) : inner ℂ x (R.π a y) = inner ℂ x (R.π g y) := by
    obtain ⟨k,hk,l,hl,rfl⟩ := hs.1 a ha
    rw [map_mul, mul_apply_eq_comp, hy l hl, map_mul,
      mul_apply_eq_comp, ← hx k hk, hr, hx k hk]
  have he' : (s.card : ℂ) * inner ℂ x (R.π g y) = 0 := by
    calc
      _ = ∑ _a ∈ s, inner ℂ x (R.π g y) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = inner ℂ x (∑ a ∈ s, R.π a y) := by rw [inner_sum]; exact (Finset.sum_congr rfl ht).symm
      _ = 0 := by rw [he, inner_smul_right, h, mul_zero]
  obtain ⟨a,ha,-⟩ := hs.2 1 K.one_mem 1 K.one_mem
  have hn : s.card ≠ 0 := Finset.card_ne_zero.mpr ⟨a,ha.1⟩
  exact (mul_eq_zero.mp he').resolve_left (by exact_mod_cast hn)

omit [Fintype S] in
private theorem total (hir : IsTopologicallyIrreducible R.π) (hr : R.PreservesInner)
    {K J : Subgroup A} {c : A → ℂ} (hc : HasSphericalCharacter R.algebraic K J c ⊤)
    (ht : ∀ g ∈ J, ∃ s, IsDoubleCosetTransversal K g s)
    (hd : ∀ g, ∃ j ∈ J, ∃ h, g = j * i h)
    (T : ContinuousMultilinearMap ℂ (fun v => (P v).V) R.V) (hn : T ≠ 0)
    (hf : ∀ a, R.Fixed K (T a))
    (he : ∀ h a, R.π (i h) (T a) = T (fun v => (P v).π (h v) (a v)))
    (x : R.V) (hx : R.Fixed K x) : x ∈ (Submodule.span ℂ (Set.range T)).topologicalClosure := by
  let W := (Submodule.span ℂ (Set.range T)).topologicalClosure
  have hW (y : R.V) (hy : y ∈ W) : R.Fixed K y := by
    intro k hk
    let L := R.π k - ContinuousLinearMap.id ℂ R.V
    have sub : Submodule.span ℂ (Set.range T) ≤ L.ker := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a,rfl⟩
      change R.π k (T a) - T a = 0
      exact sub_eq_zero.mpr (hf a k hk)
    exact sub_eq_zero.mp (show R.π k y - y = 0 from
      (Submodule.topologicalClosure_minimal _ sub L.isClosed_ker) hy)
  have hclosed : IsClosed (W : Set R.V) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace W := hclosed.completeSpace_coe
  obtain ⟨y,hy,z,hz,hx'⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W) x
  have hzfix : R.Fixed K z := by
    intro k hk
    have h' := hx k hk
    rw [hx', map_add, hW y hy k hk] at h'
    exact add_left_cancel h'
  have ha : ∃ a, T a ≠ 0 := by
    by_contra! h
    exact hn (ContinuousMultilinearMap.ext h)
  obtain ⟨a,ha⟩ := ha
  have hz0 : z = 0 := by
    apply cyclic hir z (T a) ha
    intro g
    obtain ⟨j,hj,b,rfl⟩ := hd g
    obtain ⟨s,hs⟩ := ht j hj
    rw [map_mul, mul_apply_eq_comp, he]
    refine away_pairing_zero hr hc z _ hzfix (hf _) ?_ j hj s hs
    apply (W.mem_orthogonal' z).mp hz
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self _))
  rw [hx', hz0, add_zero]
  exact hy

end SphericalTensor

open SphericalTensor in
theorem heckeSphericalTensor : HeckeSphericalTensorStatement.{z,t} := by
  intro hout F _ _ G _ D τ S B hD M Q R H _ _ N L P e i hir hr hp hu hchar hocc
  obtain ⟨c,hc⟩ := hchar
  obtain ⟨T,hn,hf,he,hp'⟩ := normalized_occurrence hr hp hu hocc
  obtain ⟨_,hK,ho,hs,_⟩ := hout B hD
  have hop : IsOpen (B.integralOff : Set (AdelicGroupPoints F G)) := by
    have hset : (B.integralOff : Set (AdelicGroupPoints F G)) =
        Function.support (D.outsideValue B.K (finitePlacesIn S)) := Set.ext fun x => (hs x).symm
    rwa [hset]
  have ht (g : AdelicGroupPoints F G) (hg : g ∈ awayKernel F G S) :
      ∃ s, IsDoubleCosetTransversal B.unitSubgroup g s :=
    exists_isDoubleCosetTransversal _ _ B.integralOff hK hop rfl hg
  have hd (g : AdelicGroupPoints F G) : ∃ j ∈ awayKernel F G S, ∃ h, g = j * i h := by
    obtain ⟨⟨a,j⟩, rfl⟩ := (finiteSetDecomposition F G S).surjective g
    refine ⟨j.val,j.property,e a,?_⟩
    dsimp only [i, finiteSetDecomposition_apply]
    rw [e.symm_apply_apply]
    exact (commute_finiteSetInsertion F G S a j).eq
  exact ⟨⟨T, hf, total (P := P) hir hr hc ht hd T hn hf he, hp', he⟩⟩

end Langlands.Stabilization.Global
