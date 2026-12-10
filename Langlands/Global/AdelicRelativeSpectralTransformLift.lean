import Langlands.Global.AdelicRelativeSpectralTransformSpaces
import Langlands.Global.AdelicIntertwiningParameterShift
import Langlands.Global.AdelicImaginaryIntertwiningProperties
import Langlands.Global.AdelicRelativeAmbientParameterProduct
import Langlands.Global.AdelicSpectralCoordinateProduct
import Langlands.Global.AdelicSymmetricFamilyDensity
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Global.AdelicEisensteinLineContinuation
import Langlands.Global.LocalWavePacketMainTermLimitProof

/-! # Lifting families on the relative parameters to Arthur's families -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct ENNReal NNReal

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic

section Parameters

variable {F : Type} [Field F] {G P M P' M' : GroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {l : M ⟶ P} {p' : P' ⟶ G} {l' : M' ⟶ P'}

/-- The map `λ ↦ wλ` of a Weyl conjugation fixes the parameters pulled back from `G`. -/
theorem realWeylParameter_realCharacterParameterPullback
    (hl' : IsRationalLeviSubgroup l') {π' : P' ⟶ M'} (hπ' : l' ≫ π' = 𝟙 M')
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}
    (hw : IsWeylConjugation p l p' l' w c) (ν : RealCharacterParameter F G) :
    realWeylParameter l c π' (realCharacterParameterPullback p ν) =
      realCharacterParameterPullback p' ν := by
  apply imaginaryParameter_injective P'
  rw [← weylParameter_imaginaryParameter, imaginaryParameter_pullback,
    imaginaryParameter_pullback]
  exact weylParameter_parameterRestrict (pL := 𝟙 G) inferInstance p (Category.comp_id p) p'
    (Category.comp_id p') hl' hπ' hw w
    (by rw [show ((𝟙 G : G ⟶ G).hom.hom) = 𝟙 G.X from rfl, Category.comp_id]) _

end Parameters

section Dense

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- In the closure `V` of the span of a set `S₀`, the elements of `S₀` span a dense subspace. -/
theorem dense_span_preimage_topologicalClosure (S₀ : Set E) :
    Dense (Submodule.span ℂ (Subtype.val ⁻¹' S₀ : Set (Submodule.span ℂ S₀).topologicalClosure) :
      Set (Submodule.span ℂ S₀).topologicalClosure) := by
  set V := (Submodule.span ℂ S₀).topologicalClosure with hV
  have h1 : ((Submodule.span ℂ (Subtype.val ⁻¹' S₀ : Set V)).map V.subtype : Set E) =
      Submodule.span ℂ S₀ := by
    rw [Submodule.map_span]
    congr 2
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Submodule.coe_subtype, Subtype.exists,
      exists_and_left, exists_prop, exists_eq_right_right, and_iff_left_iff_imp]
    intro hx
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span hx)
  rw [dense_iff_closure_eq, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Set.eq_univ_iff_forall]
  intro x
  have h2 : (Subtype.val '' ((Submodule.span ℂ (Subtype.val ⁻¹' S₀ : Set V)) : Set V)) =
      (Submodule.span ℂ S₀ : Set E) := by
    rw [← h1, Submodule.map_coe]
    rfl
  rw [Set.mem_preimage]
  erw [h2]
  rw [← Submodule.topologicalClosure_coe]
  exact x.2

end Dense

section ProductLift

variable {X₁ X₂ X₃ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]
  {m₁ : Measure X₁} {m₂ : Measure X₂} {m₃ : Measure X₃} [SFinite m₁] [SFinite m₂]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [SFinite m₁] [SFinite m₂] in
/-- For square integrable `b` and `f`, `(y, z) ↦ b(z) • f(y)` is square integrable for the
product measure. -/
theorem memLp_two_prod_smul {b : X₂ → ℂ} (hb : MemLp b 2 m₂) {f : X₁ → H} (hf : MemLp f 2 m₁) :
    MemLp (fun x : X₁ × X₂ => b x.2 • f x.1) 2 (m₁.prod m₂) := by
  have hmeas : AEStronglyMeasurable (fun x : X₁ × X₂ => b x.2 • f x.1) (m₁.prod m₂) :=
    hb.aestronglyMeasurable.comp_snd.smul hf.aestronglyMeasurable.comp_fst
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  have h1 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have h2 := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).1 hb
  refine (h1.mul_prod h2).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [norm_smul, mul_pow, mul_comm]

omit [SFinite m₁] [SFinite m₂] in
/-- The pointwise inner product of two square integrable functions is integrable. -/
theorem integrable_inner_of_memLp {X : Type*} [MeasurableSpace X] {ν : Measure X} {f g : X → H}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) : Integrable (fun x => inner ℂ (f x) (g x)) ν :=
  (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr (by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2])

/-- An almost everywhere property on `X₃` holds, for almost every `z`, at `χ⁻¹(y, z)` for almost
every `y`, when `χ : X₃ ≃ X₁ × X₂` carries `m₃` to the product measure. -/
theorem ae_ae_symm_of_measurePreserving (χ : X₃ ≃ᵐ X₁ × X₂)
    (hχ : MeasurePreserving χ m₃ (m₁.prod m₂)) {Q : X₃ → Prop} (h : ∀ᵐ x ∂m₃, Q x) :
    ∀ᵐ z ∂m₂, ∀ᵐ y ∂m₁, Q (χ.symm (y, z)) := by
  have h1 : ∀ᵐ q ∂(m₁.prod m₂), Q (χ.symm q) :=
    (MeasurePreserving.symm χ hχ).quasiMeasurePreserving.ae h
  have h2 : ∀ᵐ q ∂(m₂.prod m₁), Q (χ.symm q.swap) :=
    (Measure.measurePreserving_swap :
      MeasurePreserving Prod.swap (m₂.prod m₁) (m₁.prod m₂)).quasiMeasurePreserving.ae h1
  exact Measure.ae_ae_of_ae_prod h2

omit [InnerProductSpace ℂ H] in
/-- For a square integrable `f` on `X₃ ≃ X₁ × X₂`, almost every slice `y ↦ f(χ⁻¹(y, z))` is
square integrable. -/
theorem ae_memLp_slice (χ : X₃ ≃ᵐ X₁ × X₂) (hχ : MeasurePreserving χ m₃ (m₁.prod m₂))
    (f : Lp H 2 m₃) : ∀ᵐ z ∂m₂, MemLp (fun y => (f : X₃ → H) (χ.symm (y, z))) 2 m₁ := by
  have h1 : MemLp (fun q : X₂ × X₁ => (f : X₃ → H) (χ.symm q.swap)) 2 (m₂.prod m₁) :=
    ((Lp.memLp f).comp_measurePreserving (MeasurePreserving.symm χ hχ)).comp_measurePreserving
      (Measure.measurePreserving_swap :
        MeasurePreserving Prod.swap (m₂.prod m₁) (m₁.prod m₂))
  have h2 := (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).1 h1
  filter_upwards [h1.aestronglyMeasurable.prodMk_left, h2.prod_right_ae] with z hz1 hz2
  exact (memLp_two_iff_integrable_sq_norm hz1).2 hz2

omit [SFinite m₁] [SFinite m₂] in
/-- The product lift `x ↦ b(z) • f(y)`, `(y, z) = χ x`, is square integrable. -/
theorem memLp_productLift (χ : X₃ ≃ᵐ X₁ × X₂) (hχ : MeasurePreserving χ m₃ (m₁.prod m₂))
    {b : X₂ → ℂ} (hb : MemLp b 2 m₂) (f : Lp H 2 m₁) :
    MemLp (fun x => b (χ x).2 • f (χ x).1) 2 m₃ :=
  (memLp_two_prod_smul hb (Lp.memLp f)).comp_measurePreserving hχ

/-- The product lift scales inner products by `∫ ‖b‖²`. -/
theorem inner_productLift (χ : X₃ ≃ᵐ X₁ × X₂) (hχ : MeasurePreserving χ m₃ (m₁.prod m₂))
    {b : X₂ → ℂ} (hb : MemLp b 2 m₂) (f g : Lp H 2 m₁) :
    inner ℂ ((memLp_productLift χ hχ hb f).toLp _) ((memLp_productLift χ hχ hb g).toLp _) =
      ((∫ z, ‖b z‖ ^ 2 ∂m₂ : ℝ) : ℂ) * inner ℂ f g := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ x, inner ℂ (((memLp_productLift χ hχ hb f).toLp _ : Lp H 2 m₃) x)
      (((memLp_productLift χ hχ hb g).toLp _ : Lp H 2 m₃) x) ∂m₃ =
      ∫ x, inner ℂ (b (χ x).2 • f (χ x).1) (b (χ x).2 • g (χ x).1) ∂m₃ := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_productLift χ hχ hb f).coeFn_toLp,
      (memLp_productLift χ hχ hb g).coeFn_toLp] with x hx hy
    rw [hx, hy]
  rw [h1, hχ.integral_comp' (fun q : X₁ × X₂ => inner ℂ (b q.2 • f q.1) (b q.2 • g q.1))]
  have h3 : (fun q : X₁ × X₂ => inner ℂ (b q.2 • f q.1) (b q.2 • g q.1)) =
      fun q => inner ℂ (f q.1) (g q.1) * ((‖b q.2‖ ^ 2 : ℝ) : ℂ) := by
    funext q
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul, mul_comm]
    push_cast
    rfl
  rw [h3, integral_prod_mul (fun y => inner ℂ (f y) (g y)) (fun z => ((‖b z‖ ^ 2 : ℝ) : ℂ)),
    mul_comm]
  congr 1
  exact integral_complex_ofReal

end ProductLift

section FamilyLift

variable {I : Type*} [Fintype I] {X₁ X₃ : I → Type*} {X₂ : Type*}
  [∀ i, MeasurableSpace (X₁ i)] [MeasurableSpace X₂] [∀ i, MeasurableSpace (X₃ i)]
  {m₁ : ∀ i, Measure (X₁ i)} {m₂ : Measure X₂} {m₃ : ∀ i, Measure (X₃ i)}
  {H : I → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

/-- The lift of a family `(Φ_i)` to the family `x ↦ b(z) • Φ_i(y)`, `(y, z) = χ_i x`. -/
def familyProductLift (χ : ∀ i, X₃ i ≃ᵐ X₁ i × X₂)
    (hχ : ∀ i, MeasurePreserving (χ i) (m₃ i) ((m₁ i).prod m₂))
    {b : X₂ → ℂ} (hb : MemLp b 2 m₂) (Φ : PiLp 2 fun i => Lp (H i) 2 (m₁ i)) :
    PiLp 2 fun i => Lp (H i) 2 (m₃ i) :=
  WithLp.toLp 2 fun i => (memLp_productLift (χ i) (hχ i) hb (Φ i)).toLp _

omit [Fintype I] in
theorem familyProductLift_ae (χ : ∀ i, X₃ i ≃ᵐ X₁ i × X₂)
    (hχ : ∀ i, MeasurePreserving (χ i) (m₃ i) ((m₁ i).prod m₂))
    {b : X₂ → ℂ} (hb : MemLp b 2 m₂) (Φ : PiLp 2 fun i => Lp (H i) 2 (m₁ i)) (i : I) :
    (familyProductLift χ hχ hb Φ i : X₃ i → H i) =ᵐ[m₃ i]
      fun x => b (χ i x).2 • (Φ i : X₁ i → H i) (χ i x).1 :=
  (memLp_productLift (χ i) (hχ i) hb (Φ i)).coeFn_toLp

/-- The family lift scales inner products by `∫ ‖b‖²`. -/
theorem inner_familyProductLift [∀ i, SFinite (m₁ i)] [SFinite m₂]
    (χ : ∀ i, X₃ i ≃ᵐ X₁ i × X₂)
    (hχ : ∀ i, MeasurePreserving (χ i) (m₃ i) ((m₁ i).prod m₂))
    {b : X₂ → ℂ} (hb : MemLp b 2 m₂) (Φ Ψ : PiLp 2 fun i => Lp (H i) 2 (m₁ i)) :
    inner ℂ (familyProductLift χ hχ hb Φ) (familyProductLift χ hχ hb Ψ) =
      ((∫ z, ‖b z‖ ^ 2 ∂m₂ : ℝ) : ℂ) * inner ℂ Φ Ψ := by
  simp only [familyProductLift, PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => inner_productLift (χ i) (hχ i) hb (Φ i) (Ψ i)

omit [Fintype I] in
/-- Intertwining relations pass to the family lift: if `W` covers `τ × id` in the charts `χ` and
`A x` depends only on the first chart coordinate, `A x = A₀ (χ_i x).1`, then
`Φ_{i'}(τ y) = A₀ y Φ_i(y)` almost everywhere implies the same relation for the lift. -/
theorem familyProductLift_ae_intertwined (χ : ∀ i, X₃ i ≃ᵐ X₁ i × X₂)
    (hχ : ∀ i, MeasurePreserving (χ i) (m₃ i) ((m₁ i).prod m₂))
    {b : X₂ → ℂ} (hb : MemLp b 2 m₂) (Φ : PiLp 2 fun i => Lp (H i) 2 (m₁ i)) {i i' : I}
    {ν₁ : Measure (X₁ i)} {ν₃ : Measure (X₃ i)} (W : X₃ i → X₃ i') (τ : X₁ i → X₁ i')
    (A : X₃ i → H i →L[ℂ] H i') (A₀ : X₁ i → H i →L[ℂ] H i')
    (hWχ : ∀ x, χ i' (W x) = (τ (χ i x).1, (χ i x).2)) (hA : ∀ x, A x = A₀ (χ i x).1)
    (hW : Filter.Tendsto W (ae ν₃) (ae (m₃ i'))) (h₃ : ae ν₃ ≤ ae (m₃ i))
    (hfst : Filter.Tendsto (fun x => (χ i x).1) (ae ν₃) (ae ν₁))
    (hΦ : ∀ᵐ y ∂ν₁, (Φ i' : X₁ i' → H i') (τ y) = A₀ y ((Φ i : X₁ i → H i) y)) :
    ∀ᵐ x ∂ν₃, (familyProductLift χ hχ hb Φ i' : X₃ i' → H i') (W x) =
      A x ((familyProductLift χ hχ hb Φ i : X₃ i → H i) x) := by
  filter_upwards [h₃ (familyProductLift_ae χ hχ hb Φ i),
    hW.eventually (familyProductLift_ae χ hχ hb Φ i'), hfst.eventually hΦ] with x h1 h2 h3
  rw [h2, h1, hWχ, map_smul, hA]
  exact congrArg (b (χ i x).2 • ·) h3

/-- **Orthogonality to a family lift by slices.** If for almost every `z` the slices
`y ↦ F_i(χ_i⁻¹(y, z))` satisfy `∑ i, ∫ ⟪F_i(χ_i⁻¹(y, z)), Ψ_i(y)⟫ dy = 0`, then `F` is orthogonal
to the lift `x ↦ b(z) • Ψ_i(y)` of `Ψ`, for every square integrable `b`. -/
theorem inner_familyProductLift_eq_zero [∀ i, SFinite (m₁ i)] [SFinite m₂]
    (χ : ∀ i, X₃ i ≃ᵐ X₁ i × X₂)
    (hχ : ∀ i, MeasurePreserving (χ i) (m₃ i) ((m₁ i).prod m₂))
    {b : X₂ → ℂ} (hb : MemLp b 2 m₂) (F : PiLp 2 fun i => Lp (H i) 2 (m₃ i))
    (Ψ : PiLp 2 fun i => Lp (H i) 2 (m₁ i))
    (h : ∀ᵐ z ∂m₂, ∑ i, ∫ y, inner ℂ ((F i : X₃ i → H i) ((χ i).symm (y, z)))
      ((Ψ i : X₁ i → H i) y) ∂(m₁ i) = 0) :
    inner ℂ F (familyProductLift χ hχ hb Ψ) = 0 := by
  have hint : ∀ i, Integrable (fun q : X₁ i × X₂ =>
      inner ℂ ((F i : X₃ i → H i) ((χ i).symm q)) (b q.2 • (Ψ i : X₁ i → H i) q.1))
      ((m₁ i).prod m₂) := fun i =>
    integrable_inner_of_memLp
      ((Lp.memLp (F i)).comp_measurePreserving (MeasurePreserving.symm (χ i) (hχ i)))
      (memLp_two_prod_smul hb (Lp.memLp (Ψ i)))
  have hslice : ∀ i, (fun z => ∫ y, inner ℂ ((F i : X₃ i → H i) ((χ i).symm (y, z)))
      (b z • (Ψ i : X₁ i → H i) y) ∂(m₁ i)) = fun z => b z * ∫ y, inner ℂ
        ((F i : X₃ i → H i) ((χ i).symm (y, z))) ((Ψ i : X₁ i → H i) y) ∂(m₁ i) := fun i => by
    funext z
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact inner_smul_right _ _ _
  have hcomp : ∀ i, inner ℂ (F i) (familyProductLift χ hχ hb Ψ i) = ∫ z, b z * ∫ y, inner ℂ
      ((F i : X₃ i → H i) ((χ i).symm (y, z))) ((Ψ i : X₁ i → H i) y) ∂(m₁ i) ∂m₂ := by
    intro i
    rw [L2.inner_def, ← hslice i]
    have h1 : ∫ x, inner ℂ ((F i : X₃ i → H i) x)
        ((familyProductLift χ hχ hb Ψ i : X₃ i → H i) x) ∂(m₃ i) =
        ∫ x, (fun q : X₁ i × X₂ => inner ℂ ((F i : X₃ i → H i) ((χ i).symm q))
          (b q.2 • (Ψ i : X₁ i → H i) q.1)) (χ i x) ∂(m₃ i) := by
      refine integral_congr_ae ?_
      filter_upwards [familyProductLift_ae χ hχ hb Ψ i] with x hx
      rw [hx, MeasurableEquiv.symm_apply_apply]
    rw [h1]
    exact ((hχ i).integral_comp' _).trans (integral_prod_symm _ (hint i))
  rw [PiLp.inner_apply]
  simp_rw [hcomp]
  rw [← integral_finsetSum _ fun i _ => by
    rw [← hslice i]
    exact (hint i).integral_prod_right]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h] with z hz
  rw [Pi.zero_apply, ← Finset.mul_sum, hz, mul_zero]

omit [∀ i, InnerProductSpace ℂ (H i)] in
/-- For almost every `z`, the slices `y ↦ F_i(χ_i⁻¹(y, z))` of a square integrable family are the
components of a square integrable family. -/
theorem ae_exists_slice [∀ i, SFinite (m₁ i)] [SFinite m₂] (χ : ∀ i, X₃ i ≃ᵐ X₁ i × X₂)
    (hχ : ∀ i, MeasurePreserving (χ i) (m₃ i) ((m₁ i).prod m₂))
    (F : PiLp 2 fun i => Lp (H i) 2 (m₃ i)) :
    ∀ᵐ z ∂m₂, ∃ S : PiLp 2 (fun i => Lp (H i) 2 (m₁ i)), ∀ i,
      (S i : X₁ i → H i) =ᵐ[m₁ i] fun y => (F i : X₃ i → H i) ((χ i).symm (y, z)) := by
  have h := ae_all_iff.2 fun i => ae_memLp_slice (χ i) (hχ i) (F i)
  filter_upwards [h] with z hz
  exact ⟨WithLp.toLp 2 fun i => (hz i).toLp _, fun i => (hz i).coeFn_toLp⟩

/-- **Orthogonality to a family lift by slice families.** If for almost every `z` every family `S`
whose components are the slices `y ↦ F_i(χ_i⁻¹(y, z))` is orthogonal to `Ψ`, then `F` is
orthogonal to the lift of `Ψ`. -/
theorem inner_familyProductLift_eq_zero_of_slices [∀ i, SFinite (m₁ i)] [SFinite m₂]
    (χ : ∀ i, X₃ i ≃ᵐ X₁ i × X₂)
    (hχ : ∀ i, MeasurePreserving (χ i) (m₃ i) ((m₁ i).prod m₂))
    {b : X₂ → ℂ} (hb : MemLp b 2 m₂) (F : PiLp 2 fun i => Lp (H i) 2 (m₃ i))
    (Ψ : PiLp 2 fun i => Lp (H i) 2 (m₁ i))
    (h : ∀ᵐ z ∂m₂, ∀ S : PiLp 2 (fun i => Lp (H i) 2 (m₁ i)),
      (∀ i, (S i : X₁ i → H i) =ᵐ[m₁ i] fun y => (F i : X₃ i → H i) ((χ i).symm (y, z))) →
        inner ℂ S Ψ = 0) :
    inner ℂ F (familyProductLift χ hχ hb Ψ) = 0 := by
  refine inner_familyProductLift_eq_zero χ hχ hb F Ψ ?_
  filter_upwards [h, ae_exists_slice χ hχ F] with z hz hS
  refine Eq.trans ?_ (hz hS.choose hS.choose_spec)
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hS.choose_spec i] with y hy
  rw [hy]

omit [Fintype I] [∀ i, InnerProductSpace ℂ (H i)] in
/-- An almost everywhere property of `F_i` passes to the slice families, for almost every `z`. -/
theorem ae_slice_property [∀ i, SFinite (m₁ i)] [SFinite m₂] (χ : ∀ i, X₃ i ≃ᵐ X₁ i × X₂)
    (hχ : ∀ i, MeasurePreserving (χ i) (m₃ i) ((m₁ i).prod m₂))
    (F : PiLp 2 fun i => Lp (H i) 2 (m₃ i)) {i : I} {ν₃ : Measure (X₃ i)}
    (h₃ : ae (m₃ i) ≤ ae ν₃) {Q : X₃ i → H i → Prop}
    (hF : ∀ᵐ x ∂ν₃, Q x ((F i : X₃ i → H i) x)) :
    ∀ᵐ z ∂m₂, ∀ S : PiLp 2 (fun i => Lp (H i) 2 (m₁ i)),
      ((S i : X₁ i → H i) =ᵐ[m₁ i] fun y => (F i : X₃ i → H i) ((χ i).symm (y, z))) →
        ∀ᵐ y ∂(m₁ i), Q ((χ i).symm (y, z)) ((S i : X₁ i → H i) y) := by
  filter_upwards [ae_ae_symm_of_measurePreserving (χ i) (hχ i) (h₃ hF)] with z hz S hS
  filter_upwards [hz, hS] with y h1 h2
  rw [h2]
  exact h1

omit [Fintype I] in
/-- Intertwining relations pass to the slice families: if `W` covers `τ × id` in the charts `χ`
and `A x = A₀ (χ_i x).1`, then `F_{i'}(W x) = A x F_i(x)` almost everywhere implies, for almost
every `z`, `S_{i'}(τ y) = A₀ y S_i(y)` for almost every `y`. -/
theorem ae_slice_intertwined [∀ i, SFinite (m₁ i)] [SFinite m₂] (χ : ∀ i, X₃ i ≃ᵐ X₁ i × X₂)
    (hχ : ∀ i, MeasurePreserving (χ i) (m₃ i) ((m₁ i).prod m₂))
    (F : PiLp 2 fun i => Lp (H i) 2 (m₃ i)) {i i' : I}
    {ν₁ : Measure (X₁ i)} {ν₃ : Measure (X₃ i)} (W : X₃ i → X₃ i') (τ : X₁ i → X₁ i')
    (A : X₃ i → H i →L[ℂ] H i') (A₀ : X₁ i → H i →L[ℂ] H i')
    (hWχ : ∀ x, χ i' (W x) = (τ (χ i x).1, (χ i x).2)) (hA : ∀ x, A x = A₀ (χ i x).1)
    (h₃ : ae (m₃ i) ≤ ae ν₃) (h₁ : ae ν₁ ≤ ae (m₁ i))
    (hτ : Filter.Tendsto τ (ae ν₁) (ae (m₁ i')))
    (hF : ∀ᵐ x ∂ν₃, (F i' : X₃ i' → H i') (W x) = A x ((F i : X₃ i → H i) x)) :
    ∀ᵐ z ∂m₂, ∀ S : PiLp 2 (fun i => Lp (H i) 2 (m₁ i)),
      ((S i : X₁ i → H i) =ᵐ[m₁ i] fun y => (F i : X₃ i → H i) ((χ i).symm (y, z))) →
      ((S i' : X₁ i' → H i') =ᵐ[m₁ i'] fun y => (F i' : X₃ i' → H i') ((χ i').symm (y, z))) →
        ∀ᵐ y ∂ν₁, (S i' : X₁ i' → H i') (τ y) = A₀ y ((S i : X₁ i → H i) y) := by
  filter_upwards [ae_ae_symm_of_measurePreserving (χ i) (hχ i) (h₃ hF)] with z hz S hS hS'
  filter_upwards [h₁ hz, hτ.eventually hS', h₁ hS] with y h1 h2 h3
  have hW : W ((χ i).symm (y, z)) = (χ i').symm (τ y, z) := by
    have h4 := hWχ ((χ i).symm (y, z))
    rw [MeasurableEquiv.apply_symm_apply] at h4
    rw [← h4, MeasurableEquiv.symm_apply_apply]
  rw [h2, h3, ← hW, h1, hA, MeasurableEquiv.apply_symm_apply]

end FamilyLift

section Chart

/-- A volume-preserving linear chart `ℝ^m × ℝ^nG ≃ ℝ^n` carries the product of the measures
`spectralMeasure` to `spectralMeasure n`. -/
theorem measurePreserving_spectralMeasure_prod_of_linearEquiv {m nG n : ℕ}
    (C : ((Fin m → ℝ) × (Fin nG → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ))
    (hC : MeasurePreserving C volume volume) :
    MeasurePreserving C ((spectralMeasure m).prod (spectralMeasure nG)) (spectralMeasure n) := by
  let S := (spectralCoordinateProduct m nG).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hS : MeasurePreserving S volume volume :=
    measurePreserving_spectralCoordinateProduct_volume m nG
  let L : (Fin (m + nG) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    C.toLinearMap ∘ₗ (spectralCoordinateProduct m nG).symm.toLinearMap
  have hL : MeasurePreserving L volume volume := hC.comp (MeasurePreserving.symm S hS)
  have h := (measurePreserving_spectralMeasure_of_linearMap L hL).comp
    (measurePreserving_spectralCoordinateProduct m nG)
  convert h using 1
  funext x
  simp [L]

/-- For `κ ≠ 0`, the inverse of a volume-preserving linear chart `ℝ^m × ℝ^nG ≃ ℝ^n` carries
`c • spectralMeasure n` to the product of `(c κ) • spectralMeasure m` and
`κ⁻¹ • spectralMeasure nG`. -/
theorem measurePreserving_chart_symm_smul {m nG n : ℕ}
    (C : ((Fin m → ℝ) × (Fin nG → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ))
    (hC : MeasurePreserving C volume volume) (c : ℝ≥0∞) {κ : ℝ≥0} (hκ : κ ≠ 0) :
    MeasurePreserving C.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.symm
      (c • spectralMeasure n)
      (((c * (κ : ℝ≥0∞)) • spectralMeasure m).prod (((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG)) := by
  have h : MeasurePreserving C.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
      ((spectralMeasure m).prod (spectralMeasure nG)) (spectralMeasure n) :=
    measurePreserving_spectralMeasure_prod_of_linearEquiv C hC
  have h2 := (MeasurePreserving.symm _ h).smul_measure c
  convert h2 using 1
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast hκ) ENNReal.coe_ne_top, mul_one]

/-- Restricting a smooth compactly supported function on `ℝ^n` along `y ↦ L (y, z)`, for a linear
isomorphism `L : ℝ^m × ℝ^{nG} ≃ ℝ^n`, gives a smooth compactly supported function on `ℝ^m`. -/
theorem contDiff_hasCompactSupport_comp_slice {m nG n : ℕ}
    (L : ((Fin m → ℝ) × (Fin nG → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ)) {c : (Fin n → ℝ) → ℂ}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c ∧ HasCompactSupport c) (z : Fin nG → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => c (L (y, z))) ∧ HasCompactSupport (fun y => c (L (y, z))) := by
  refine ⟨hc.1.comp (L.toContinuousLinearEquiv.contDiff.comp
    (contDiff_id.prodMk contDiff_const)), ?_⟩
  refine HasCompactSupport.intro ((hc.2.isCompact.image
    L.symm.toContinuousLinearEquiv.continuous).image continuous_fst) fun y hy => ?_
  exact image_eq_zero_of_notMem_tsupport fun h =>
    hy ⟨(y, z), ⟨L (y, z), h, L.symm_apply_apply _⟩, rfl⟩

end Chart

section RelativeChart

variable {F : Type} [Field F] [NumberField F]
  {G P M P' M' : GroupScheme (Spec (CommRingCat.of F))}
  {A A' : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine P'.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {p' : P' ⟶ G}
  [IsClosedImmersion p'.hom.hom.left] {l : M ⟶ P} {l' : M' ⟶ P'} {a : A.toGrp ⟶ M}
  {a' : A'.toGrp ⟶ M'}

/-- The chart `(y, z) ↦ e⁻¹ (er y + p^* (eG z))` of `𝔞_P^*` adapted to `𝔞_P^* = (𝔞_M^G)^* ⊕ 𝔞_G^*`
(the map of `IsRelativeParameterChart`). -/
def relativeChart (r : ParabolicRootPresentation p l a) (hG : IsConnectedReductive G)
    {nG m n : ℕ} (eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G)
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) :
    ((Fin m → ℝ) × (Fin nG → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ) :=
  ((er.prodCongr eG).trans (relativeAmbientParameterEquiv r hG)).trans e.symm

theorem relativeChart_apply (r : ParabolicRootPresentation p l a) (hG : IsConnectedReductive G)
    {nG m n : ℕ} (eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G)
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (x : (Fin m → ℝ) × (Fin nG → ℝ)) :
    relativeChart r hG eG er e x =
      e.symm ((er x.1 : RealCharacterParameter F P) + realCharacterParameterPullback p (eG x.2)) :=
  rfl

theorem IsRelativeParameterChart.measurePreserving_relativeChart
    (r : ParabolicRootPresentation p l a) (hG : IsConnectedReductive G)
    {nG m n : ℕ} {eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G}
    {er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p}
    {e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P} (h : IsRelativeParameterChart p eG er e) :
    MeasurePreserving (relativeChart r hG eG er e) volume volume :=
  h

/-- In adapted charts, the coordinate form of `λ ↦ wλ` on `𝔞_P^*` is `τ × id`. -/
theorem relativeChart_weyl (r : ParabolicRootPresentation p l a)
    (r' : ParabolicRootPresentation p' l' a') (hG : IsConnectedReductive G)
    {nG m m' n n' : ℕ} (eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G)
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    (er' : (Fin m' → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p')
    (e' : (Fin n' → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P')
    {π' : P' ⟶ M'} (hπ' : l' ≫ π' = 𝟙 M')
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}
    (hw : IsWeylConjugation p l p' l' w c) (τ : (Fin m → ℝ) → (Fin m' → ℝ))
    (hτ : ∀ y, (er' (τ y) : RealCharacterParameter F P') = realWeylParameter l c π' (er y))
    (x : (Fin m → ℝ) × (Fin nG → ℝ)) :
    e'.symm (realWeylParameter l c π' (e (relativeChart r hG eG er e x))) =
      relativeChart r' hG eG er' e' (τ x.1, x.2) := by
  rw [relativeChart_apply, relativeChart_apply, LinearEquiv.apply_symm_apply, map_add,
    realWeylParameter_realCharacterParameterPullback r'.isCompatible.levi hπ' hw, hτ]

/-- The inverse of `relativeChart`, as a measurable equivalence. -/
def relativeChartInverse (r : ParabolicRootPresentation p l a) (hG : IsConnectedReductive G)
    {nG m n : ℕ} (eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G)
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) :
    (Fin n → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin nG → ℝ) :=
  (relativeChart r hG eG er e).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.symm

theorem relativeChartInverse_apply (r : ParabolicRootPresentation p l a)
    (hG : IsConnectedReductive G) {nG m n : ℕ}
    (eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G)
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (x : Fin n → ℝ) :
    relativeChartInverse r hG eG er e x = (relativeChart r hG eG er e).symm x :=
  rfl

theorem relativeChart_relativeChartInverse (r : ParabolicRootPresentation p l a)
    (hG : IsConnectedReductive G) {nG m n : ℕ}
    (eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G)
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (x : Fin n → ℝ) :
    relativeChart r hG eG er e (relativeChartInverse r hG eG er e x) = x :=
  (relativeChart r hG eG er e).apply_symm_apply x

theorem relativeChartInverse_relativeChart (r : ParabolicRootPresentation p l a)
    (hG : IsConnectedReductive G) {nG m n : ℕ}
    (eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G)
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (x : (Fin m → ℝ) × (Fin nG → ℝ)) :
    relativeChartInverse r hG eG er e (relativeChart r hG eG er e x) = x :=
  (relativeChart r hG eG er e).symm_apply_apply x

/-- For `κ ≠ 0`, the inverse chart carries `c • spectralMeasure n` to the product of
`(c κ) • spectralMeasure m` and `κ⁻¹ • spectralMeasure nG`. -/
theorem IsRelativeParameterChart.measurePreserving_relativeChartInverse
    (r : ParabolicRootPresentation p l a) (hG : IsConnectedReductive G)
    {nG m n : ℕ} {eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G}
    {er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p}
    {e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P} (h : IsRelativeParameterChart p eG er e)
    (c : ℝ≥0∞) {κ : ℝ≥0} (hκ : κ ≠ 0) :
    MeasurePreserving (relativeChartInverse r hG eG er e) (c • spectralMeasure n)
      (((c * (κ : ℝ≥0∞)) • spectralMeasure m).prod (((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG)) :=
  measurePreserving_chart_symm_smul _
    (IsRelativeParameterChart.measurePreserving_relativeChart r hG h) c hκ

/-- The first coordinate of the inverse chart is quasi-measure-preserving. -/
theorem IsRelativeParameterChart.tendsto_fst_relativeChartInverse
    (r : ParabolicRootPresentation p l a) (hG : IsConnectedReductive G)
    {nG m n : ℕ} {eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G}
    {er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p}
    {e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P} (h : IsRelativeParameterChart p eG er e) :
    Filter.Tendsto (fun x => (relativeChartInverse r hG eG er e x).1)
      (ae (spectralMeasure n)) (ae (spectralMeasure m)) := by
  have h1 : MeasurePreserving
      (relativeChart r hG eG er e).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
      ((spectralMeasure m).prod (spectralMeasure nG)) (spectralMeasure n) :=
    measurePreserving_spectralMeasure_prod_of_linearEquiv _
      (IsRelativeParameterChart.measurePreserving_relativeChart r hG h)
  exact (Measure.quasiMeasurePreserving_fst.comp
    (MeasurePreserving.symm _ h1).quasiMeasurePreserving).tendsto_ae

/-- In adapted charts, `λ ↦ wλ` covers `τ × id` under the inverse charts. -/
theorem relativeChartInverse_weyl (r : ParabolicRootPresentation p l a)
    (r' : ParabolicRootPresentation p' l' a') (hG : IsConnectedReductive G)
    {nG m m' n n' : ℕ} (eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G)
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    (er' : (Fin m' → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p')
    (e' : (Fin n' → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P')
    {π' : P' ⟶ M'} (hπ' : l' ≫ π' = 𝟙 M')
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}
    (hw : IsWeylConjugation p l p' l' w c) (τ : (Fin m → ℝ) → (Fin m' → ℝ))
    (hτ : ∀ y, (er' (τ y) : RealCharacterParameter F P') = realWeylParameter l c π' (er y))
    (x : Fin n → ℝ) :
    relativeChartInverse r' hG eG er' e' (e'.symm (realWeylParameter l c π' (e x))) =
      (τ (relativeChartInverse r hG eG er e x).1, (relativeChartInverse r hG eG er e x).2) := by
  have h := relativeChart_weyl r r' hG eG er e er' e' hπ' hw τ hτ
    (relativeChartInverse r hG eG er e x)
  rw [relativeChart_relativeChartInverse] at h
  rw [h, relativeChartInverse_relativeChart]

/-- In adapted charts with `τ` measure preserving, the coordinate form of `λ ↦ wλ` on `𝔞_P^*`
preserves Lebesgue measure. -/
theorem relativeChart_weyl_measurePreserving (r : ParabolicRootPresentation p l a)
    (r' : ParabolicRootPresentation p' l' a') (hG : IsConnectedReductive G)
    {nG m m' n n' : ℕ} {eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G}
    {er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p}
    {e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P}
    {er' : (Fin m' → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p'}
    {e' : (Fin n' → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P'}
    (hC : IsRelativeParameterChart p eG er e) (hC' : IsRelativeParameterChart p' eG er' e')
    {π' : P' ⟶ M'} (hπ' : l' ≫ π' = 𝟙 M')
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}
    (hw : IsWeylConjugation p l p' l' w c) {τ : (Fin m → ℝ) → (Fin m' → ℝ)}
    (hτ : ∀ y, (er' (τ y) : RealCharacterParameter F P') = realWeylParameter l c π' (er y))
    (hτm : MeasurePreserving τ volume volume) :
    MeasurePreserving (fun x => e'.symm (realWeylParameter l c π' (e x))) volume volume := by
  have h1 : MeasurePreserving
      (relativeChart r hG eG er e).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
      volume volume := IsRelativeParameterChart.measurePreserving_relativeChart r hG hC
  have h2 := ((IsRelativeParameterChart.measurePreserving_relativeChart r' hG hC').comp
    (hτm.prod (MeasurePreserving.id volume))).comp (MeasurePreserving.symm _ h1)
  convert h2 using 1
  funext x
  have h := relativeChartInverse_weyl r r' hG eG er e er' e' hπ' hw τ hτ x
  rw [← relativeChart_relativeChartInverse r' hG eG er' e'
    (e'.symm (realWeylParameter l c π' (e x))), h]
  rfl

end RelativeChart

section Operator

variable {F : Type} [Field F] [NumberField F]
  {G P M U P' M' U' : GroupScheme (Spec (CommRingCat.of F))}
  {A A' : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffine U.X.left]
  [IsAffine P'.X.left] [LocallyOfFiniteType P'.X.hom]
  [IsAffine M'.X.left] [LocallyOfFiniteType M'.X.hom] [IsAffine U'.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {p' : P' ⟶ G}
  [IsClosedImmersion p'.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Invariance of `M(w, λ)` under central parameters.** Operators `Mop x = M(w, i e(x))` on the
imaginary axis do not change when `e(x)` is translated by a parameter pulled back from `G`. -/
theorem IsImaginaryIntertwiningOperator.apply_add_pullback
    (hG : IsConnectedReductive G) (hK : IsIwasawaCompact p K)
    (hK' : IsIwasawaCompact p' K) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (iU : U ⟶ P) (l : M ⟶ P)
    [IsClosedImmersion (iU ≫ p).hom.hom.left] (a : A.toGrp ⟶ M)
    (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp) (iU' : U' ⟶ P')
    (l' : M' ⟶ P') [IsClosedImmersion (iU' ≫ p').hom.hom.left] (a' : A'.toGrp ⟶ M')
    (r' : ParabolicRootPresentation p' l' a') (π' : P' ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (cw : M' ⟶ M)
    (μM : Measure (AdelicGroupPoints F M)) (μM' : Measure (AdelicGroupPoints F M'))
    {n n' : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    (e' : (Fin n' → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P') (β : (Fin n → ℝ) → ℝ)
    (β' : (Fin n' → ℝ) → ℝ)
    (Mop : (Fin n → ℝ) →
      inducedHilbertSpace K hK.isCompact rho hsmooth hcalc p iU l μM e β →L[ℂ]
        inducedHilbertSpace K hK'.isCompact rho hsmooth hcalc p' iU' l' μM' e' β')
    (hMop : IsImaginaryIntertwiningOperator hK hK' rho hsmooth hcalc iU l a r hA hT iU' l' π' w
      cw μM μM' e e' β β' Mop)
    (hUR : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hUR' : LeviSubgroup.IsGeometricUnipotentRadical iU')
    (hiso' : IsIso (subgroupMultiplication l' iU')) (hπ' : l' ≫ π' = 𝟙 M')
    (hw : IsWeylConjugation p l p' l' w cw) (hKmax : IsMaximalCompactSubgroup F G K)
    (hrho : IsClosedSubgroup rho) (X : RealCharacterParameter F P)
    (ν : RealCharacterParameter F G) :
    Mop (e.symm (X + realCharacterParameterPullback p ν)) = Mop (e.symm X) := by
  classical
  have : IsClosedImmersion ((𝟙 G : G ⟶ G).hom.hom.left) := by
    change IsClosedImmersion (𝟙 G.X.left)
    infer_instance
  have hId : IsIwasawaCompact (𝟙 G) K := by
    refine ⟨hKmax.1, Set.eq_univ_of_forall fun x => ?_⟩
    have hMap : map F G G (𝟙 G) x = x := by
      change x ≫ 𝟙 G.X = x
      exact Category.comp_id _
    exact ⟨x, ⟨x, hMap⟩, 1, K.one_mem, mul_one x⟩
  set mu : ComplexCharacterParameter F P := parameterRestrict p (imaginaryParameter F G ν)
    with hmu
  have hmuX : ∀ Y : RealCharacterParameter F P,
      imaginaryParameter F P Y + mu =
        imaginaryParameter F P (Y + realCharacterParameterPullback p ν) := by
    intro Y
    rw [map_add, hmu, imaginaryParameter_pullback]
  set S₀ : Set (Lp ℂ 2 (inducedL2Measure K hK.isCompact l μM e β)) :=
    {f | ∃ φ, IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l φ ∧
      f =ᵐ[inducedL2Measure K hK.isCompact l μM e β] inducedRestriction K p l φ} with hS₀
  have hS := dense_span_preimage_topologicalClosure S₀
  refine ContinuousLinearMap.ext_on hS ?_
  rintro h ⟨v, hv, hh⟩
  obtain ⟨k, ψ, coeff, D, hψ, hD, hcoeff, R₀, hexp⟩ :=
    intertwiningSquareIntegrableExpansion F G P M U P' M' U' A A' p iU l a r hA hT p' iU' l' a'
      r' π' w cw hG hUR hUR' hiso' hπ' hw K hK hK' rho hsmooth hcalc v hKmax hrho hv
  have hexp' : ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → ∀ g,
      hK.intertwiningOperator hK' iU l iU' cw π' w v lam g =
        ∑ q, (fun q lam => coeff q (lam + mu)) q lam * ψ q g := by
    refine ⟨R₀, fun lam hlam g => ?_⟩
    rw [← hK.intertwiningOperator_add_parameterRestrict hK' hId p (Category.comp_id p) p'
      (Category.comp_id p') r'.isCompatible.levi hπ' hw w
      (by rw [show ((𝟙 G : G ⟶ G).hom.hom) = 𝟙 G.X from rfl, Category.comp_id])
      hUR'.1.isUnipotent v lam (imaginaryParameter F G ν) g]
    refine hexp _ ?_ g
    have hre : parameterRealPart F P (lam + mu) = parameterRealPart F P lam := by
      rw [map_add, hmu, ← imaginaryParameter_pullback, parameterRealPart_imaginaryParameter,
        add_zero]
    unfold ParabolicRootPresentation.IsRegularParameter at hlam ⊢
    rw [hre]
    exact hlam
  have hD' : Set.range (imaginaryParameter F P) ⊆ (· + mu) ⁻¹' D := by
    rintro _ ⟨Y, rfl⟩
    change imaginaryParameter F P Y + mu ∈ D
    rw [hmuX]
    exact hD ⟨_, rfl⟩
  have h1 := hMop v hv k ψ coeff D hψ hD hcoeff ⟨R₀, hexp⟩ h hh
    (e.symm (X + realCharacterParameterPullback p ν))
  have h2 := hMop v hv k ψ (fun q lam => coeff q (lam + mu)) ((· + mu) ⁻¹' D) hψ hD'
    (fun q => EisensteinLine.isMeromorphicInCoordinatesOn_comp_add_const (hcoeff q) mu) hexp' h
    hh (e.symm X)
  simp only [LinearEquiv.apply_symm_apply, hmuX] at h1 h2
  exact Subtype.ext (Lp.ext (h1.trans h2.symm))

set_option synthInstance.maxHeartbeats 400000 in
/-- In an adapted chart, `M(w, i e(x))` depends only on the relative coordinate of `x`. -/
theorem IsImaginaryIntertwiningOperator.apply_relativeChartInverse
    (hG : IsConnectedReductive G) (hK : IsIwasawaCompact p K)
    (hK' : IsIwasawaCompact p' K) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (iU : U ⟶ P) (l : M ⟶ P)
    [IsClosedImmersion (iU ≫ p).hom.hom.left] (a : A.toGrp ⟶ M)
    (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp) (iU' : U' ⟶ P')
    (l' : M' ⟶ P') [IsClosedImmersion (iU' ≫ p').hom.hom.left] (a' : A'.toGrp ⟶ M')
    (r' : ParabolicRootPresentation p' l' a') (π' : P' ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (cw : M' ⟶ M)
    (μM : Measure (AdelicGroupPoints F M)) (μM' : Measure (AdelicGroupPoints F M'))
    {n n' : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    (e' : (Fin n' → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P') (β : (Fin n → ℝ) → ℝ)
    (β' : (Fin n' → ℝ) → ℝ)
    (Mop : (Fin n → ℝ) →
      inducedHilbertSpace K hK.isCompact rho hsmooth hcalc p iU l μM e β →L[ℂ]
        inducedHilbertSpace K hK'.isCompact rho hsmooth hcalc p' iU' l' μM' e' β')
    (hMop : IsImaginaryIntertwiningOperator hK hK' rho hsmooth hcalc iU l a r hA hT iU' l' π' w
      cw μM μM' e e' β β' Mop)
    (hUR : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hUR' : LeviSubgroup.IsGeometricUnipotentRadical iU')
    (hiso' : IsIso (subgroupMultiplication l' iU')) (hπ' : l' ≫ π' = 𝟙 M')
    (hw : IsWeylConjugation p l p' l' w cw) (hKmax : IsMaximalCompactSubgroup F G K)
    (hrho : IsClosedSubgroup rho) {nG m : ℕ}
    (eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G)
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p) (x : Fin n → ℝ) :
    Mop x = Mop (e.symm (er (relativeChartInverse r hG eG er e x).1)) := by
  conv_lhs => rw [← relativeChart_relativeChartInverse r hG eG er e x]
  rw [relativeChart_apply]
  exact IsImaginaryIntertwiningOperator.apply_add_pullback hG hK hK' rho hsmooth hcalc iU l a r
    hA hT iU' l' a' r' π' w cw μM μM' e e' β β' Mop hMop hUR hUR' hiso' hπ' hw hKmax hrho _ _

end Operator

section RelativeFamilyLift

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {I : Type} [Fintype I] {P M U : I → GroupScheme (Spec (CommRingCat.of F))}
  {A : I → CommGroupScheme (Spec (CommRingCat.of F))}
  [∀ i, IsAffine (P i).X.left] [∀ i, LocallyOfFiniteType (P i).X.hom]
  [∀ i, IsAffine (M i).X.left] [∀ i, LocallyOfFiniteType (M i).X.hom]
  [∀ i, IsAffine (U i).X.left]
  {p : ∀ i, P i ⟶ G} [∀ i, IsClosedImmersion (p i).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : ∀ i, IsIwasawaCompact (p i) K) {N d : ℕ}
  (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (iU : ∀ i, U i ⟶ P i)
  {l : ∀ i, M i ⟶ P i} (μM : ∀ i, Measure (AdelicGroupPoints F (M i))) {n : I → ℕ}
  {e : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i)}
  (β : ∀ i, (Fin (n i) → ℝ) → ℝ) {m : I → ℕ} (nP : I → ℕ) {κ : ℝ≥0}
  {a : ∀ i, (A i).toGrp ⟶ M i} (r : ∀ i, ParabolicRootPresentation (p i) (l i) (a i))
  (hG : IsConnectedReductive G) {nG : ℕ} {eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G}
  {er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i)}

set_option synthInstance.maxHeartbeats 400000 in
/-- The lift `(L_b Φ)_i(x) = b(z) • Φ_i(y)`, `x = e_i⁻¹(er_i y + p_i^*(eG z))`, of a family on the
relative parameters to a family on the parameters `𝔞_{P i}^*`. -/
def relativeFamilyLift (hchart : ∀ i, IsRelativeParameterChart (p i) eG (er i) (e i))
    (hκ : κ ≠ 0) {b : (Fin nG → ℝ) → ℂ} (hb : MemLp b 2 (((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG))
    (Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ) :
    spectralFamilySpace hK rho hsmooth hcalc iU l μM n e β nP :=
  familyProductLift (fun i => relativeChartInverse (r i) hG eG (er i) (e i))
    (fun i => IsRelativeParameterChart.measurePreserving_relativeChartInverse (r i) hG (hchart i)
      _ hκ) hb Φ

omit [∀ i, IsAffine (U i).X.left] in
set_option synthInstance.maxHeartbeats 400000 in
/-- The lift `L_b` multiplies inner products by `∫ ‖b‖² d(κ⁻¹ • spectralMeasure nG)`. -/
theorem inner_relativeFamilyLift (hchart : ∀ i, IsRelativeParameterChart (p i) eG (er i) (e i))
    (hκ : κ ≠ 0) {b : (Fin nG → ℝ) → ℂ} (hb : MemLp b 2 (((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG))
    (Φ Ψ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ) :
    inner ℂ (relativeFamilyLift hK rho hsmooth hcalc iU μM β nP r hG hchart hκ hb Φ)
        (relativeFamilyLift hK rho hsmooth hcalc iU μM β nP r hG hchart hκ hb Ψ) =
      ((∫ z, ‖b z‖ ^ 2 ∂(((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG) : ℝ) : ℂ) * inner ℂ Φ Ψ :=
  inner_familyProductLift _ _ hb Φ Ψ

omit [Fintype I] [∀ i, IsAffine (U i).X.left] in
set_option synthInstance.maxHeartbeats 400000 in
/-- Almost everywhere, `(L_b Φ)_i(x) = b(z) • Φ_i(y)` for `(y, z)` the chart coordinates of `x`. -/
theorem relativeFamilyLift_ae (hchart : ∀ i, IsRelativeParameterChart (p i) eG (er i) (e i))
    (hκ : κ ≠ 0) {b : (Fin nG → ℝ) → ℂ} (hb : MemLp b 2 (((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG))
    (Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ) (i : I) :
    ∀ᵐ x ∂(spectralMeasure (n i)),
      relativeFamilyLift hK rho hsmooth hcalc iU μM β nP r hG hchart hκ hb Φ i x =
        b (relativeChartInverse (r i) hG eG (er i) (e i) x).2 •
          Φ i (relativeChartInverse (r i) hG eG (er i) (e i) x).1 :=
  ae_spectralMeasure_le_smul (n i) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top (nP i)))
    (familyProductLift_ae (fun i => relativeChartInverse (r i) hG eG (er i) (e i))
      (fun i => IsRelativeParameterChart.measurePreserving_relativeChartInverse (r i) hG
        (hchart i) _ hκ) hb Φ i)

omit [Fintype I] in
set_option synthInstance.maxHeartbeats 400000 in
/-- The lift of a Weyl-compatible family on the relative parameters is Weyl compatible in the
sense of Arthur (`symmetricFamilySpace`). -/
theorem relativeFamilyLift_mem_symmetricFamilySpace
    [∀ i, IsClosedImmersion (iU i ≫ p i).hom.hom.left]
    [∀ i, Mono (r i).data.i.hom.hom.left] [∀ i, Fintype (relativeWeylGroup (r i).data.i)]
    [∀ i, Mono (CommGroupScheme.groupHom (r i).data.f).hom.hom.left]
    (hA : ∀ i, IsSplitTorus (A i).toGrp) (hT : ∀ i, IsSplitTorus (r i).data.T.toGrp)
    {π : ∀ i, P i ⟶ M i} (hUR : ∀ i, LeviSubgroup.IsGeometricUnipotentRadical (iU i))
    (hiso : ∀ i, IsIso (subgroupMultiplication (l i) (iU i))) (hπ : ∀ i, l i ≫ π i = 𝟙 (M i))
    (hKmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)
    (hchart : ∀ i, IsRelativeParameterChart (p i) eG (er i) (e i)) (hκ : κ ≠ 0)
    {T : I → I → Type} {w : ∀ i i', T i i' → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)}
    {cw : ∀ i i', T i i' → (M i' ⟶ M i)}
    (hw : ∀ i i' t, IsWeylConjugation (p i) (l i) (p i') (l i') (w i i' t) (cw i i' t))
    {τ : ∀ i i', T i i' → (Fin (m i) → ℝ) → (Fin (m i') → ℝ)}
    (hτrel : ∀ i i' t y, (er i' (τ i i' t y) : RealCharacterParameter F (P i')) =
      realWeylParameter (l i) (cw i i' t) (π i') (er i y))
    (hτ : ∀ i i' t, MeasurePreserving (τ i i' t) volume volume)
    (Mop : ∀ i i', T i i' → (Fin (n i) → ℝ) →
        inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
            (e i) (β i) →L[ℂ]
          inducedHilbertSpace K (hK i').isCompact rho hsmooth hcalc (p i') (iU i') (l i')
            (μM i') (e i') (β i'))
    (hMop : ∀ i i' t, IsImaginaryIntertwiningOperator (hK i) (hK i') rho hsmooth hcalc (iU i)
      (l i) (a i) (r i) (hA i) (hT i) (iU i') (l i') (π i') (w i i' t) (cw i i' t) (μM i) (μM i')
      (e i) (e i') (β i) (β i') (Mop i i' t))
    {b : (Fin nG → ℝ) → ℂ} (hb : MemLp b 2 (((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG))
    (Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ)
    (hΦ : Φ ∈ relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ hκ T er τ
      hτ Mop) :
    relativeFamilyLift hK rho hsmooth hcalc iU μM β nP r hG hchart hκ hb Φ ∈
      symmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β nP T cw π
        (fun i i' t => relativeChart_weyl_measurePreserving (r i) (r i') hG (hchart i) (hchart i')
          (hπ i') (hw i i' t) (hτrel i i' t) (hτ i i' t)) Mop := by
  intro i i' t
  have hc : ∀ j, ((nP j : ℝ≥0∞))⁻¹ ≠ 0 := fun j =>
    ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hW : Filter.Tendsto
      (fun x => (e i').symm (realWeylParameter (l i) (cw i i' t) (π i') (e i x)))
      (ae (spectralMeasure (n i))) (ae (((nP i' : ℝ≥0∞))⁻¹ • spectralMeasure (n i'))) := by
    rw [ae_spectralMeasure_eq, ae_smul_spectralMeasure_eq _ (hc i')]
    exact (relativeChart_weyl_measurePreserving (r i) (r i') hG (hchart i) (hchart i')
      (hπ i') (hw i i' t) (hτrel i i' t) (hτ i i' t)).quasiMeasurePreserving.tendsto_ae
  exact familyProductLift_ae_intertwined (fun i => relativeChartInverse (r i) hG eG (er i) (e i))
      (fun i => IsRelativeParameterChart.measurePreserving_relativeChartInverse (r i) hG
        (hchart i) _ hκ) hb Φ
    (ν₁ := spectralMeasure (m i)) (ν₃ := spectralMeasure (n i))
    (fun x => (e i').symm (realWeylParameter (l i) (cw i i' t) (π i') (e i x))) (τ i i' t)
    (Mop i i' t) (fun y => Mop i i' t ((e i).symm (er i y : RealCharacterParameter F (P i))))
    (fun x => relativeChartInverse_weyl (r i) (r i') hG eG (er i) (e i) (er i') (e i') (hπ i')
      (hw i i' t) (τ i i' t) (hτrel i i' t) x)
    (fun x => IsImaginaryIntertwiningOperator.apply_relativeChartInverse hG (hK i) (hK i') rho
      hsmooth hcalc (iU i) (l i) (a i) (r i) (hA i) (hT i) (iU i') (l i') (a i') (r i') (π i')
      (w i i' t) (cw i i' t) (μM i) (μM i') (e i) (e i') (β i) (β i') (Mop i i' t) (hMop i i' t)
      (hUR i) (hUR i') (hiso i') (hπ i') (hw i i' t) hKmax hrho eG (er i) x)
    hW (ae_spectralMeasure_le_smul (n i) (hc i))
    (IsRelativeParameterChart.tendsto_fst_relativeChartInverse (r i) hG (hchart i))
    (hΦ i i' t)

omit [Fintype I] [∀ i, IsAffine (U i).X.left] in
set_option synthInstance.maxHeartbeats 400000 in
/-- The lift of a smooth compactly supported family on the relative parameters by a smooth
compactly supported `b` is a smooth compactly supported family, with coefficients
`c i j (y) * b (z)` in the chart coordinates `(y, z)`. -/
theorem relativeFamilyLift_isSmoothCompactFamily
    (hchart : ∀ i, IsRelativeParameterChart (p i) eG (er i) (e i))
    (hκ : κ ≠ 0) {b : (Fin nG → ℝ) → ℂ} (hb : MemLp b 2 (((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG))
    (hbs : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ)
    {k : I → ℕ} {v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ}
    {c : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ}
    (hΦ : IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m nP κ k v c Φ) :
    IsSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β nP k v
      (fun i j x => c i j (relativeChartInverse (r i) hG eG (er i) (e i) x).1 *
        b (relativeChartInverse (r i) hG eG (er i) (e i) x).2)
      (relativeFamilyLift hK rho hsmooth hcalc iU μM β nP r hG hchart hκ hb Φ) := by
  refine ⟨hΦ.1, fun i j => ⟨?_, ?_⟩, fun i => ?_⟩
  · have hL : ContDiff ℝ (⊤ : ℕ∞) (relativeChartInverse (r i) hG eG (er i) (e i)) :=
      (relativeChart (r i) hG eG (er i) (e i)).symm.toContinuousLinearEquiv.contDiff
    exact ((hΦ.2.1 i j).1.comp (contDiff_fst.comp hL)).mul (hbs.comp (contDiff_snd.comp hL))
  · have hprod : HasCompactSupport
        (fun q : (Fin (m i) → ℝ) × (Fin nG → ℝ) => c i j q.1 * b q.2) := by
      refine HasCompactSupport.intro ((hΦ.2.1 i j).2.isCompact.prod hbc.isCompact)
        fun q hq => ?_
      simp only [Set.mem_prod, not_and_or] at hq
      rcases hq with hq | hq
      · simp [image_eq_zero_of_notMem_tsupport hq]
      · simp [image_eq_zero_of_notMem_tsupport hq]
    exact hprod.comp_homeomorph
      (relativeChart (r i) hG eG (er i) (e i)).symm.toContinuousLinearEquiv.toHomeomorph
  · have hfst : Filter.Tendsto (fun x => (relativeChartInverse (r i) hG eG (er i) (e i) x).1)
        (ae (spectralMeasure (n i)))
        (ae ((((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i))) :=
      (IsRelativeParameterChart.tendsto_fst_relativeChartInverse (r i) hG (hchart i)).mono_right
        (ae_spectralMeasure_le_smul (m i) (mul_ne_zero
          (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) (ENNReal.coe_ne_zero.2 hκ)))
    filter_upwards [relativeFamilyLift_ae hK rho hsmooth hcalc iU μM β nP r hG hchart hκ hb Φ i,
      hfst.eventually (hΦ.2.2 i)] with x h1 h2
    rw [h1, Submodule.coe_smul]
    filter_upwards [Lp.coeFn_smul (b (relativeChartInverse (r i) hG eG (er i) (e i) x).2)
      ((Φ i (relativeChartInverse (r i) hG eG (er i) (e i) x).1 : inducedHilbertSpace K
        (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i) (e i) (β i)) :
          Lp ℂ 2 (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i))), h2]
      with q hq1 hq2
    rw [hq1, Pi.smul_apply, hq2]
    simp only [inducedRestriction, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

omit [Fintype I] [∀ i, IsAffine (U i).X.left] in
set_option synthInstance.maxHeartbeats 400000 in
/-- A family on the parameters `𝔞_{P i}^*` is orthogonal to the lift `L_b Ψ` as soon as, for
almost every `z`, every family on the relative parameters whose components are the slices
`y ↦ Φ_i(e_i⁻¹(er_i y + p_i^* eG z))` is orthogonal to `Ψ`. -/
theorem inner_relativeFamilyLift_eq_zero_of_slices [Fintype I]
    (hchart : ∀ i, IsRelativeParameterChart (p i) eG (er i) (e i))
    (hκ : κ ≠ 0) {b : (Fin nG → ℝ) → ℂ} (hb : MemLp b 2 (((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG))
    (Φ : spectralFamilySpace hK rho hsmooth hcalc iU l μM n e β nP)
    (Ψ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ)
    (h : ∀ᵐ z ∂(((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG),
      ∀ S : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ,
        (∀ i, ⇑(S i) =ᵐ[(((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)]
          fun y => Φ i ((relativeChartInverse (r i) hG eG (er i) (e i)).symm (y, z))) →
        inner ℂ S Ψ = 0) :
    inner ℂ Φ (relativeFamilyLift hK rho hsmooth hcalc iU μM β nP r hG hchart hκ hb Ψ) = 0 :=
  inner_familyProductLift_eq_zero_of_slices _ _ hb Φ Ψ h

omit [∀ i, IsAffine (U i).X.left] in
set_option synthInstance.maxHeartbeats 400000 in
/-- For a smooth compactly supported family `Φ` with coefficients `c`, almost every slice family
is smooth and compactly supported on the relative parameters, with coefficients
`y ↦ c i j (e_i⁻¹(er_i y + p_i^* eG z))`. -/
theorem ae_relativeSlice_isRelativeSmoothCompactFamily
    (hchart : ∀ i, IsRelativeParameterChart (p i) eG (er i) (e i)) (hκ : κ ≠ 0)
    (Φ : spectralFamilySpace hK rho hsmooth hcalc iU l μM n e β nP)
    {k : I → ℕ} {v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ}
    {c : ∀ i, Fin (k i) → (Fin (n i) → ℝ) → ℂ}
    (hΦ : IsSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β nP k v c Φ) :
    ∀ᵐ z ∂(((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG),
      ∀ S : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ,
        (∀ i, ⇑(S i) =ᵐ[(((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)]
          fun y => Φ i ((relativeChartInverse (r i) hG eG (er i) (e i)).symm (y, z))) →
        IsRelativeSmoothCompactFamily hK rho hsmooth hcalc iU l μM n e β m nP κ k v
          (fun i j y => c i j ((relativeChartInverse (r i) hG eG (er i) (e i)).symm (y, z))) S := by
  have h : ∀ i, ∀ᵐ z ∂(((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG),
      ∀ S : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ,
        (⇑(S i) =ᵐ[(((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)]
          fun y => Φ i ((relativeChartInverse (r i) hG eG (er i) (e i)).symm (y, z))) →
        ∀ᵐ y ∂((((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)),
          ⇑(S i y : Lp ℂ 2 (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i)))
            =ᵐ[inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i)]
            inducedRestriction K (p i) (l i) (fun g => ∑ j,
              c i j ((relativeChartInverse (r i) hG eG (er i) (e i)).symm (y, z)) * v i j g) :=
    fun i => ae_slice_property (fun i => relativeChartInverse (r i) hG eG (er i) (e i))
      (fun i => IsRelativeParameterChart.measurePreserving_relativeChartInverse (r i) hG
        (hchart i) _ hκ) Φ (i := i) (ν₃ := spectralMeasure (n i))
      Measure.smul_absolutelyContinuous.ae_le
      (Q := fun x (h : inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i)
        (μM i) (e i) (β i)) =>
        ⇑(h : Lp ℂ 2 (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i)))
          =ᵐ[inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i)]
          inducedRestriction K (p i) (l i) (fun g => ∑ j, c i j x * v i j g))
      (hΦ.2.2 i)
  filter_upwards [ae_all_iff.2 h] with z hz S hS
  exact ⟨hΦ.1, fun i j => contDiff_hasCompactSupport_comp_slice
    (relativeChart (r i) hG eG (er i) (e i)) (hΦ.2.1 i j) z, fun i => hz i S (hS i)⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- For a family `Φ` that is Weyl compatible in the sense of Arthur, almost every slice family is
Weyl compatible on the relative parameters. -/
theorem ae_relativeSlice_mem_relativeSymmetricFamilySpace
    [∀ i, IsClosedImmersion (iU i ≫ p i).hom.hom.left]
    [∀ i, Mono (r i).data.i.hom.hom.left] [∀ i, Fintype (relativeWeylGroup (r i).data.i)]
    [∀ i, Mono (CommGroupScheme.groupHom (r i).data.f).hom.hom.left]
    (hA : ∀ i, IsSplitTorus (A i).toGrp) (hT : ∀ i, IsSplitTorus (r i).data.T.toGrp)
    {π : ∀ i, P i ⟶ M i} (hUR : ∀ i, LeviSubgroup.IsGeometricUnipotentRadical (iU i))
    (hiso : ∀ i, IsIso (subgroupMultiplication (l i) (iU i))) (hπ : ∀ i, l i ≫ π i = 𝟙 (M i))
    (hKmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho)
    (hchart : ∀ i, IsRelativeParameterChart (p i) eG (er i) (e i)) (hκ : κ ≠ 0)
    {T : I → I → Type} [∀ i i', Fintype (T i i')]
    {w : ∀ i i', T i i' → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)}
    {cw : ∀ i i', T i i' → (M i' ⟶ M i)}
    (hw : ∀ i i' t, IsWeylConjugation (p i) (l i) (p i') (l i') (w i i' t) (cw i i' t))
    {τ : ∀ i i', T i i' → (Fin (m i) → ℝ) → (Fin (m i') → ℝ)}
    (hτrel : ∀ i i' t y, (er i' (τ i i' t y) : RealCharacterParameter F (P i')) =
      realWeylParameter (l i) (cw i i' t) (π i') (er i y))
    (hτ : ∀ i i' t, MeasurePreserving (τ i i' t) volume volume)
    (Mop : ∀ i i', T i i' → (Fin (n i) → ℝ) →
        inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
            (e i) (β i) →L[ℂ]
          inducedHilbertSpace K (hK i').isCompact rho hsmooth hcalc (p i') (iU i') (l i')
            (μM i') (e i') (β i'))
    (hMop : ∀ i i' t, IsImaginaryIntertwiningOperator (hK i) (hK i') rho hsmooth hcalc (iU i)
      (l i) (a i) (r i) (hA i) (hT i) (iU i') (l i') (π i') (w i i' t) (cw i i' t) (μM i) (μM i')
      (e i) (e i') (β i) (β i') (Mop i i' t))
    (hwA : ∀ i i' t, MeasurePreserving
      (fun x => (e i').symm (realWeylParameter (l i) (cw i i' t) (π i') (e i x))) volume volume)
    (Φ : spectralFamilySpace hK rho hsmooth hcalc iU l μM n e β nP)
    (hΦ : Φ ∈ symmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β nP T cw π hwA Mop) :
    ∀ᵐ z ∂(((κ : ℝ≥0∞))⁻¹ • spectralMeasure nG),
      ∀ S : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ,
        (∀ i, ⇑(S i) =ᵐ[(((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)]
          fun y => Φ i ((relativeChartInverse (r i) hG eG (er i) (e i)).symm (y, z))) →
        S ∈ relativeSymmetricFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ hκ T er τ
          hτ Mop := by
  have hc : ∀ j, ((nP j : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞) ≠ 0 := fun j =>
    mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) (ENNReal.coe_ne_zero.2 hκ)
  have h := fun i i' t => ae_slice_intertwined
    (fun i => relativeChartInverse (r i) hG eG (er i) (e i))
    (fun i => IsRelativeParameterChart.measurePreserving_relativeChartInverse (r i) hG
      (hchart i) _ hκ) Φ (ν₁ := spectralMeasure (m i)) (ν₃ := spectralMeasure (n i))
    (fun x => (e i').symm (realWeylParameter (l i) (cw i i' t) (π i') (e i x))) (τ i i' t)
    (Mop i i' t) (fun y => Mop i i' t ((e i).symm (er i y : RealCharacterParameter F (P i))))
    (fun x => relativeChartInverse_weyl (r i) (r i') hG eG (er i) (e i) (er i') (e i') (hπ i')
      (hw i i' t) (τ i i' t) (hτrel i i' t) x)
    (fun x => IsImaginaryIntertwiningOperator.apply_relativeChartInverse hG (hK i) (hK i') rho
      hsmooth hcalc (iU i) (l i) (a i) (r i) (hA i) (hT i) (iU i') (l i') (a i') (r i') (π i')
      (w i i' t) (cw i i' t) (μM i) (μM i') (e i) (e i') (β i) (β i') (Mop i i' t) (hMop i i' t)
      (hUR i) (hUR i') (hiso i') (hπ i') (hw i i' t) hKmax hrho eG (er i) x)
    Measure.smul_absolutelyContinuous.ae_le (ae_spectralMeasure_le_smul (m i) (hc i))
    (tendsto_ae_smul_spectralMeasure (hτ i i' t) (hc i')) (hΦ i i' t)
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun i' => ae_all_iff.2 fun t => h i i' t]
    with z hz S hS i i' t
  exact hz i i' t S (hS i) (hS i')

end RelativeFamilyLift

end Langlands.Global
