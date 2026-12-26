import Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
import Langlands.LinearAlgebra.GMFamilySplittingMeasures
import Langlands.LinearAlgebra.GMFamilyGramVolume
import Langlands.LinearAlgebra.GMFamilyCentralSlice

/-! # Proof of semi-global splitting by local expansion -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory Classical Finset Langlands.GMFamily
open scoped TensorProduct

universe u v w x r t b

namespace SemiGlobal

section Volume

variable {E : Type r} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U W Y : Submodule ℝ E}

private theorem join_volume {I J : Type} [Fintype I] [Fintype J] {b : I → E} {c : J → E}
    (hb : LinearIndependent ℝ b) (hc : LinearIndependent ℝ c)
    (hu : Submodule.span ℝ (Set.range b) = U) (hw : Submodule.span ℝ (Set.range c) = W)
    (hd : Disjoint U W) :
    LinearIndependent ℝ (Sum.elim b c) ∧
    Submodule.span ℝ (Set.range (Sum.elim b c)) = U ⊔ W ∧
    gramVolume (Sum.elim b c) = measureFactor U W (U ⊔ W) * gramVolume b * gramVolume c := by
  subst U W
  refine ⟨hb.sum_type hc hd, by rw [Set.Sum.elim_range, Submodule.span_union], ?_⟩
  let B := Module.Basis.span hb
  let C := Module.Basis.span hc
  have hm := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ (Set.range b))
    (Submodule.span ℝ (Set.range c))
  rw [hd.eq_bot, finrank_bot, add_zero] at hm
  have hv := gramVolume_sum_eq_measureFactor B C hm.symm
  have eb : (fun i => (B i : E)) = b := funext (Module.Basis.coe_span_apply _)
  have ec : (fun i => (C i : E)) = c := funext (Module.Basis.coe_span_apply _)
  rw [← gramVolume_subtype _ B, ← gramVolume_subtype _ C, eb, ec] at hv
  exact hv

private theorem basis_family (U : Submodule ℝ E) :
    ∃ b : Fin (Module.finrank ℝ U) → E, LinearIndependent ℝ b ∧
      Submodule.span ℝ (Set.range b) = U := by
  let b := (stdOrthonormalBasis ℝ U).toBasis
  refine ⟨U.subtype ∘ b,
    b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr U.injective_subtype), ?_⟩
  rw [Set.range_comp, Submodule.span_image, Module.Basis.span_eq, Submodule.map_top,
    Submodule.range_subtype]

private theorem volume_assoc_of_disjoint (hd : Disjoint U W) (ht : Disjoint (U ⊔ W) Y) :
    measureFactor U W (U ⊔ W) * measureFactor (U ⊔ W) Y (U ⊔ W ⊔ Y) =
    measureFactor W Y (W ⊔ Y) * measureFactor U (W ⊔ Y) (U ⊔ (W ⊔ Y)) := by
  obtain ⟨b, hb, hu⟩ := basis_family U
  obtain ⟨c, hc, hw⟩ := basis_family W
  obtain ⟨d, hd', hy⟩ := basis_family Y
  obtain ⟨hbc, hbc', vbc⟩ := join_volume hb hc hu hw hd
  obtain ⟨hcd, hcd', vcd⟩ := join_volume hc hd' hw hy (ht.mono_left le_sup_right)
  have h₁ := (join_volume hbc hd' hbc' hy ht).2.2
  have h₂ := (join_volume hb hcd hu hcd' (hd.disjoint_sup_right_of_disjoint_sup_left ht)).2.2
  have he : gramVolume (Sum.elim (Sum.elim b c) d) =
      gramVolume (Sum.elim b (Sum.elim c d)) := by
    rw [← gramVolume_reindex (Equiv.sumAssoc _ _ _) (Sum.elim b (Sum.elim c d))]
    congr 1
    funext i
    rcases i with (i | j) | k <;> rfl
  rw [h₁, h₂, vbc, vcd] at he
  have hn := mul_pos (mul_pos ((gramVolume_pos_iff b).mpr hb) ((gramVolume_pos_iff c).mpr hc))
    ((gramVolume_pos_iff d).mpr hd')
  apply mul_right_cancel₀ hn.ne'
  linear_combination he

private theorem volume_ne_zero {U W : Submodule ℝ E} :
    measureFactor U W (U ⊔ W) ≠ 0 ↔ Disjoint U W := by
  rw [measureFactor_ne_zero_iff le_sup_left le_sup_right, and_iff_left rfl]

/-- Rebracketing of the volume factors also holds when a sum is not direct:
then both sides vanish. -/
private theorem volume_assoc (U W Y : Submodule ℝ E) :
    measureFactor U W (U ⊔ W) * measureFactor (U ⊔ W) Y (U ⊔ W ⊔ Y) =
    measureFactor W Y (W ⊔ Y) * measureFactor U (W ⊔ Y) (U ⊔ (W ⊔ Y)) := by
  by_cases h : Disjoint U W ∧ Disjoint (U ⊔ W) Y
  · exact volume_assoc_of_disjoint h.1 h.2
  have h' : ¬ (Disjoint W Y ∧ Disjoint U (W ⊔ Y)) := fun e =>
    h ⟨e.2.mono_right le_sup_left, e.1.disjoint_sup_left_of_disjoint_sup_right e.2⟩
  rw [← volume_ne_zero, ← volume_ne_zero, ← mul_ne_zero_iff, not_not] at h h'
  exact h.trans h'.symm

private theorem unit_volume (U : Submodule ℝ E) :
    gramVolume (fun i => ((stdOrthonormalBasis ℝ U i : U) : E)) = 1 := by
  have aux {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ U) : gramVolume b = 1 := by
    change Real.sqrt (Matrix.gram ℝ b).det = 1
    rw [Matrix.gram_eq_one_iff_orthonormal.mpr b.orthonormal, Matrix.det_one, Real.sqrt_one]
  rw [gramVolume_subtype, aux]

private theorem volume_orthogonal {K X : Submodule ℝ E} (h : X ≤ Kᗮ) :
    measureFactor K X (K ⊔ X) = 1 := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq K X
  rw [(K.orthogonal_disjoint.mono_right h).eq_bot, finrank_bot, add_zero] at hd
  rw [measureFactor, ite_eq_left hd.symm, gramVolume_sumElim_of_orthogonal,
    unit_volume, unit_volume, one_mul]
  intro i j
  exact Submodule.inner_right_of_mem_orthogonal (stdOrthonormalBasis ℝ K i).property
    (h (stdOrthonormalBasis ℝ X j).property)

/-- Passing to the relative spaces over `K ≤ L` in the second factor. -/
private theorem relative_volume (M K L : Submodule ℝ E) (h : K ≤ L) :
    measureFactor M K (M ⊔ K) *
      measureFactor (Kᗮ ⊓ (M ⊔ K)) (Kᗮ ⊓ L) (Kᗮ ⊓ (M ⊔ L)) =
      measureFactor M L (M ⊔ L) := by
  let X := Kᗮ ⊓ (M ⊔ K)
  let Y := Kᗮ ⊓ L
  have hX : X ≤ Kᗮ := inf_le_left
  have hY : Y ≤ Kᗮ := inf_le_left
  have hXY : X ⊔ Y ≤ Kᗮ := sup_le hX hY
  have hP : K ⊔ X = M ⊔ K :=
    Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection le_sup_right
  have hL : K ⊔ Y = L := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h
  have hG : M ⊔ K ⊔ Y = M ⊔ L := by rw [sup_assoc, hL]
  have hG' : K ⊔ (X ⊔ Y) = M ⊔ L := by rw [← sup_assoc, hP, hG]
  have hrel : Kᗮ ⊓ (M ⊔ L) = X ⊔ Y := by
    rw [← hG', inf_comm, sup_comm K, sup_inf_assoc_of_le _ hXY,
      K.inf_orthogonal_eq_bot, sup_bot_eq]
  have h₁ := volume_assoc M K Y
  rw [volume_orthogonal hY, one_mul, hL, hG] at h₁
  have h₂ := volume_assoc K X Y
  rw [volume_orthogonal hX, one_mul, volume_orthogonal hXY, mul_one, hP, hG] at h₂
  rw [hrel, ← h₂]
  exact h₁

end Volume

/-- VIII.1.5(1) with the diagonal term included: the recursion and the
expansion are the same identity. -/
private theorem recursion_iff {κ : Type w} [PartialOrder κ] [Fintype κ]
    {A : κ → Tests.{u,v}} (C : CompactSystem A) {V : Type t} [AddCommGroup V] [Module ℂ V]
    (φ : ∀ G, (A G).Test →ₗ[ℂ] V) (θ : CompactSystem.Row A V) :
    C.Recursion φ θ ↔ C.Expansion φ θ := by
  have key (G : κ) (f : (A G).Test) : ∑ L, θ L (C.cφ L G f) =
      θ G ((A G).classOf f) + ∑ L ∈ univ.filter (· < G), θ L (C.cφ L G f) := by
    rw [← add_sum_erase _ _ (mem_univ G), C.diag]
    congr 1
    symm
    refine sum_subset (fun L hL => ?_) (fun L hL hn => ?_)
    · exact mem_erase.mpr ⟨(mem_filter.mp hL).2.ne, mem_univ L⟩
    · have hle : ¬ L ≤ G := fun h =>
        hn (mem_filter.mpr ⟨mem_univ L, lt_of_le_of_ne h (mem_erase.mp hL).1⟩)
      rw [C.off L G hle, LinearMap.zero_apply, map_zero]
  refine forall_congr' fun G => forall_congr' fun f => ?_
  rw [key, eq_sub_iff_add_eq, eq_comm]

end SemiGlobal

variable {Γ : Type w} [PartialOrder Γ] {E : Type r} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The product of the two splitting coefficients over a local tuple `k`. -/
theorem PlaceSpaces.product {K : Type x} [PartialOrder K] (P : PlaceSpaces Γ K E) (g : Γ)
    (k l : K) : P.d (P.lift k) k * P.above k g l = if k ≤ l then P.d g l else 0 := by
  by_cases h : k ≤ l
  · by_cases he : P.lift l = g
    · subst g
      rw [PlaceSpaces.d, PlaceSpaces.above, PlaceSpaces.d, ite_eq_left rfl,
        ite_eq_left ⟨h, rfl⟩, ite_eq_left h, ite_eq_left rfl, P.span, P.span]
      exact SemiGlobal.relative_volume _ _ _ (P.mono h)
    · simp [PlaceSpaces.above, PlaceSpaces.d, he, h]
  · simp [PlaceSpaces.above, h]

namespace SemiGlobal

variable {ι : Type t} [Fintype ι] {Λ : ι → Type x} [∀ v, PartialOrder (Λ v)]
    {A : Γ → Tests.{u,v}} {B : ∀ v, Λ v → Tests.{u,v}}

/-- On a pure tensor the tensor evaluation is the product of the local values. -/
theorem evaluate_pure {M : ι → Type u} [∀ v, AddCommGroup (M v)] [∀ v, Module ℂ (M v)]
    (F : ∀ v, M v →ₗ[ℂ] ℂ) (y : ∀ v, M v) :
    evaluate F (PiTensorProduct.tprod ℂ y) = ∏ v, F v (y v) := by
  rw [evaluate, PiTensorProduct.lift.tprod]
  rfl

variable {P : PlaceSpaces Γ (∀ v, Λ v) E} {D : Terms A B} {C : CompactSystem A}
    {L : ∀ v, CompactSystem (B v)} {J : ∀ v l, (B v l).Test →ₗ[ℂ] ℂ}
    {I : ∀ v, CompactSystem.Row (B v) ℂ}

/-- The term indexed by the local tuple `k` in the product of the local expansions. -/
private def localTerm (L : ∀ v, CompactSystem (B v)) (I : ∀ v, CompactSystem.Row (B v) ℂ)
    (l k : ∀ v, Λ v) : (⨂[ℂ] v, (B v (l v)).Test) →ₗ[ℂ] ℂ :=
  (evaluate (fun v => I v (k v))).comp (PiTensorProduct.map (fun v => (L v).cφ (k v) (l v)))

private theorem localTerm_off (l k : ∀ v, Λ v) (h : ¬ k ≤ l) : localTerm L I l k = 0 := by
  obtain ⟨v, hv⟩ := not_forall.mp h
  apply PiTensorProduct.ext
  ext f
  simp only [localTerm, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    PiTensorProduct.map_tprod, evaluate_pure, LinearMap.zero_apply]
  exact prod_eq_zero (mem_univ v) (by rw [(L v).off _ _ hv, LinearMap.zero_apply, map_zero])

variable [∀ v, Fintype (Λ v)]

private theorem expand_product (hr : ∀ v, (L v).Recursion (J v) (I v)) (l : ∀ v, Λ v) :
    evaluate (fun v => J v (l v)) = ∑ k, localTerm L I l k := by
  apply PiTensorProduct.ext
  ext f
  have h (v : ι) := ((recursion_iff (L v) (J v) (I v)).mp (hr v)) (l v) (f v)
  simp only [localTerm, LinearMap.compMultilinearMap_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, evaluate_pure, PiTensorProduct.map_tprod, h]
  exact Fintype.prod_sum fun v k => I v k ((L v).cφ k (l v) (f v))

variable [Fintype Γ]

private theorem split_at (hs : Splitting P D C L) (I : ∀ v, CompactSystem.Row (B v) ℂ)
    (g : Γ) (k : ∀ v, Λ v) (f : (A g).Test) :
    ∑ p, (P.d p k : ℂ) * evaluate (fun v => I v (k v)) (D.orbital p k (C.cφ p g f)) =
      ∑ l, (P.d g l : ℂ) * localTerm L I l k (D.test g l f) := by
  rw [sum_eq_single_of_mem (P.lift k) (mem_univ _)
    (fun p _ hp => by simp [PlaceSpaces.d, Ne.symm hp])]
  calc
    _ = ∑ l, (P.d (P.lift k) k : ℂ) * ((P.above k g l : ℂ) *
        localTerm L I l k (D.test g l f)) := by
      by_cases hn : P.d (P.lift k) k = 0
      · simp [hn]
      by_cases h : P.lift k ≤ g
      · rw [hs g k h hn, map_sum, mul_sum]
        simp only [map_smul, smul_eq_mul, localTerm, LinearMap.comp_apply]
      · rw [C.off _ _ h, LinearMap.zero_apply, map_zero, map_zero, mul_zero]
        symm
        refine sum_eq_zero fun l _ => ?_
        have hx : ¬ (k ≤ l ∧ P.lift l = g) := fun a => h (a.2 ▸ P.ordered a.1)
        simp [PlaceSpaces.above, hx]
    _ = _ := by
      refine sum_congr rfl fun l _ => ?_
      rw [← mul_assoc, ← Complex.ofReal_mul, P.product]
      by_cases hl : k ≤ l
      · rw [ite_eq_left hl]
      · rw [ite_eq_right hl, localTerm_off l k hl, LinearMap.zero_apply, mul_zero, mul_zero]

/-- The semi-global recursion from the local recursions and the splitting of
constant terms. -/
theorem recursion (hs : Splitting P D C L) (hr : ∀ v, (L v).Recursion (J v) (I v)) :
    C.Recursion (onTests P D J) (onClasses P D I) := by
  apply (recursion_iff C _ _).mpr
  intro g f
  simp only [onTests, onClasses, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, smul_eq_mul, expand_product hr, mul_sum]
  rw [sum_comm]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun k _ => split_at hs I g k f

variable {Y : Type b} [MeasurableSpace Y] {μ : Measure Y}

private theorem integrate {K : Type*} [Fintype K] (c : K → ℝ) (f : K → Y → ℂ)
    (hi : ∀ l, c l ≠ 0 → Integrable (f l) μ) :
    Integrable (fun y => ∑ l, (c l : ℂ) * f l y) μ ∧
    (∫ y, ∑ l, (c l : ℂ) * f l y ∂μ) = ∑ l, (c l : ℂ) * ∫ y, f l y ∂μ := by
  have h : ∀ l ∈ (univ : Finset K), Integrable (fun y => (c l : ℂ) * f l y) μ := by
    intro l _
    by_cases hl : c l = 0
    · simp [hl]
    · exact (hi l hl).const_mul _
  refine ⟨integrable_finsetSum _ h, ?_⟩
  rw [integral_finsetSum _ h]
  simp_rw [integral_const_mul]

end SemiGlobal

open SemiGlobal

theorem semiGlobal : SemiGlobalStatement.{u,v,w,x,r,t,b} := by
  intro Γ _ _ E _ _ _ ι _ Λ _ _ A B P D C L hs
  refine ⟨?_, fun J I hr => recursion hs hr, ?_⟩
  · intro g k l
    rw [P.product]
    by_cases h : k ≤ l <;> simp [h]
  intro Y _ μ J I J₀ I₀ hr hr₀ hi hj
  have hJ (g : Γ) (f : (A g).Test) :
      Integrable (fun y => onTests P D (J y) g f) μ ∧
      (∫ y, onTests P D (J y) g f ∂μ) = J₀ g f := by
    rw [hj]
    simp only [onTests, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, smul_eq_mul]
    exact integrate (P.d g) (fun l y => evaluate (fun v => J y v (l v)) (D.test g l f))
      fun l hl => (hi g l hl).1 f
  have hI (g : Γ) (q : (A g).Q) :
      Integrable (fun y => onClasses P D (I y) g q) μ ∧
      (∫ y, onClasses P D (I y) g q ∂μ) = ∑ l, (P.d g l : ℂ) * ∫ y,
        evaluate (fun v => I y v (l v)) (D.orbital g l q) ∂μ := by
    simp only [onClasses, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, smul_eq_mul]
    exact integrate (P.d g) (fun l y => evaluate (fun v => I y v (l v)) (D.orbital g l q))
      fun l hl => (hi g l hl).2 q
  have he (g : Γ) (q : (A g).Q) : I₀ g q = ∫ y, onClasses P D (I y) g q ∂μ := by
    induction g using WellFoundedLT.induction with
    | ind g ih =>
      obtain ⟨f, rfl⟩ := (A g).kernel.mkQ_surjective q
      change I₀ g ((A g).classOf f) = ∫ y, onClasses P D (I y) g ((A g).classOf f) ∂μ
      have hlow : ∀ p ∈ univ.filter (· < g),
          Integrable (fun y => onClasses P D (I y) p (C.cφ p g f)) μ :=
        fun p _ => (hI p _).1
      rw [hr₀ g f]
      simp_rw [show ∀ y, onClasses P D (I y) g ((A g).classOf f) = _ from
        fun y => recursion hs (hr y) g f]
      rw [integral_sub (hJ g f).1 (integrable_finsetSum _ hlow), (hJ g f).2,
        integral_finsetSum _ hlow]
      congr 1
      exact sum_congr rfl fun p hp => ih p (mem_filter.mp hp).2 _
  intro g q
  have ht := (he g q).trans (hI g q).2
  refine ⟨ht, fun f hf => ht.trans (sum_congr rfl fun l _ => ?_)⟩
  by_cases hl : P.d g l = 0
  · simp [hl]
  · simp only [hf l hl, evaluate_pure]

end Langlands.Stabilization.Local.WeightedCharacters
