import Langlands.Representation.NormalizedIntertwining.Archimedean.CoefficientFunction
import Langlands.Representation.NormalizedIntertwining.Archimedean.OrbitFubini

/-!
# Invariance, covariance and evaluations of the coefficient function

Invariance of the coefficient function under the common radical, covariance under the Levi with
the modulus of the common radical, and its evaluation through the value of `f` or of `g`. See
the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-! ### Slices under left translation -/

/-- The slice of a function invariant under the unipotent radical does not change under left
translation by the radical. -/
theorem slice_unipotent_mul (s : Fin B.length → ℂ) {φ : Langlands.GeneralLinear N F → ℂ}
    (hU : ∀ u ∈ B.unipotentSubgroup F, ∀ g, φ (u * g) = φ g)
    {u : Langlands.GeneralLinear N F} (hu : u ∈ B.unipotentSubgroup F)
    (z : Langlands.GeneralLinear N F) : slice B s φ (u * z) = slice B s φ z := by
  funext m
  have hu' := B.levi_conj_mem_unipotentSubgroup F m hu
  simp only [slice]
  congr 1
  rw [show B.leviEmbedding F m * (u * z) = (B.leviEmbedding F m * u * (B.leviEmbedding F m)⁻¹) *
    (B.leviEmbedding F m * z) by group, hU _ hu']

/-- Left translation by the Levi multiplies the slice by the inducing character and translates it
on the right. -/
theorem slice_levi_mul (s : Fin B.length → ℂ) {φ : Langlands.GeneralLinear N F → ℂ}
    (hU : ∀ u ∈ B.unipotentSubgroup F, ∀ g, φ (u * g) = φ g) (m₀ : B.Levi F)
    (z : Langlands.GeneralLinear N F) :
    slice B s φ (B.leviEmbedding F m₀ * z) =
      inducingCharacter B s m₀ • rightShift m₀ (slice B s φ z) := by
  have h := slice_unipotent_levi_mul s hU (one_mem _) m₀ z
  rw [one_mul] at h
  exact h

theorem blockNorm_mul {n : ℕ} (A : BlockShape n) (m m' : A.Levi F) (i : Fin A.length) :
    blockNorm A (m * m') i = blockNorm A m i * blockNorm A m' i := by
  simp only [blockNorm, Pi.mul_apply, Units.val_mul, Matrix.det_mul, norm_mul, mul_pow]

/-- The inducing character is invariant under right multiplication by the compact Levi. -/
theorem inducingCharacter_mul_compact (s : Fin B.length → ℂ) (y q : B.Levi F)
    (hq : ∀ i, q i ∈ unitaryCompact F (B.size i)) :
    inducingCharacter B s (y * q) = inducingCharacter B s y := by
  rw [inducingCharacter_eq_prod, inducingCharacter_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [blockNorm_mul, blockNorm_eq_one_of_mem B q i (hq i), mul_one]

/-! ### Hermitian symmetry -/

/-- A sesquilinear form that is the product of Hermitian forms on the tensor products of
`K`-finite functions is Hermitian on their span. -/
theorem apply_eq_conj_apply {π : Blocks F B} (h : ∀ i, InvariantPositiveForm (π i).gkRep)
    (H₀ : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ)
    (hH₀ : ∀ v w : ∀ i, (π i).KFinite,
      H₀ (kFiniteProduct π v) (kFiniteProduct π w) = ∏ i, (h i).inner (v i) (w i))
    {a b : B.Levi F → ℂ} (ha : a ∈ kFiniteLeviProduct π) (hb : b ∈ kFiniteLeviProduct π) :
    H₀ a b = starRingEnd ℂ (H₀ b a) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      rw [hH₀, hH₀, map_prod]
      exact Finset.prod_congr rfl fun i _ => ((h i).conj_inner_symm (v i) (w i)).symm
    | zero => rw [map_zero, map_zero, LinearMap.zero_apply, map_zero]
    | add y z _ _ hy hz =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, hy, hz]
    | smul c y _ hy =>
      rw [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hy,
        map_mul, Complex.conj_conj]
  | zero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero]
  | add x y _ _ hx hy =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, hx, hy]
  | smul c x _ hx =>
    rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, hx,
      map_mul]

/-! ### The coefficient function -/

section Coefficient

local instance unitaryBorelCP {n : ℕ} : MeasurableSpace (unitaryCompact F n) := borel _

variable (κ : LeviTensor.CompactFactor F N) (σ : Equiv.Perm (Fin B.length))
  {μK : ∀ i, Measure (unitaryCompact F (B.size i))} {π : Blocks F B}
  {h : ∀ i, InvariantPositiveForm (π i).gkRep}
  (s : Fin B.length → ℂ) (s' : Fin (permutedShape B σ).length → ℂ)

include κ in
/-- **Representations of the value of `g`.** If `g` is invariant under the unipotent radical of
`σB` and its slices at the points of `K` lie in the tensor products of the `K`-finite functions,
then every value `gValue z` is `c R(y) u` for a function `u` with a tensor datum. -/
theorem gValue_rep
    (hi : ∀ i (u : (π i).KFinite), ∃ θ, ∀ w : (π i).KFinite, (h i).inner u w =
      orbitFunctional (μK i) θ (w : Langlands.GeneralLinear (B.size i) F → ℂ))
    {g : Langlands.GeneralLinear N F → ℂ}
    (hgU : ∀ u ∈ (permutedShape B σ).unipotentSubgroup F, ∀ z, g (u * z) = g z)
    (hgK : ∀ k : unitaryCompact F N,
      slice (permutedShape B σ) s' g k ∈ kFiniteLeviProduct (permutedBlocks σ π))
    (z : Langlands.GeneralLinear N F) :
    ∃ (c : ℂ) (y : B.Levi F) (Du : TensorDatum μK h),
      gValue σ s' g z = c • rightShift y Du.toFun := by
  obtain ⟨y, hy⟩ := permutedLevi_surjective B σ
    (κ.leviPart (permutedShape B σ) (weylRepresentative F B σ * z))
  have hmem := leviPullback_mem σ (hgK ⟨κ.part (weylRepresentative F B σ * z), κ.part_mem _⟩)
  obtain ⟨Du, hDu⟩ := exists_tensorDatum hi hmem
  refine ⟨inducingCharacter (permutedShape B σ) s'
    (κ.leviPart (permutedShape B σ) (weylRepresentative F B σ * z)), y, Du, ?_⟩
  rw [hDu]
  unfold gValue
  rw [slice_eq_compactFactor κ (permutedShape B σ) s' hgU, ← hy]
  rfl

variable [∀ i, IsFiniteMeasure (μK i)] [∀ i, SigmaFinite (μK i)]
  (hii : ∀ i (u v : (π i).KFinite)
      (θu θv : Langlands.GeneralLinear (B.size i) F →₀ C(unitaryCompact F (B.size i), ℂ)),
      (∀ w : (π i).KFinite, (h i).inner u w =
        orbitFunctional (μK i) θu (w : Langlands.GeneralLinear (B.size i) F → ℂ)) →
      (∀ w : (π i).KFinite, (h i).inner v w =
        orbitFunctional (μK i) θv (w : Langlands.GeneralLinear (B.size i) F → ℂ)) →
      ∀ x, orbitFunctional (μK i) θu (fun y => (v : Langlands.GeneralLinear (B.size i) F → ℂ)
          (y * x)) =
        starRingEnd ℂ (orbitFunctional (μK i) θv
          (fun y => (u : Langlands.GeneralLinear (B.size i) F → ℂ) (y * x⁻¹))))
  {ι : Type} [Fintype ι] (x : ι → Langlands.GeneralLinear N F) (E : ι → TensorDatum μK h)
  {f g : Langlands.GeneralLinear N F → ℂ}
  (hf : ∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g)
  (hexp : ∀ k : unitaryCompact F N, slice B s f k = ∑ a, f (x a * k) • (E a).toFun)

include hii hexp hf in
/-- **Invariance under the common radical.** -/
theorem coefficientFunction_common_mul
    (hgU : ∀ u ∈ (permutedShape B σ).unipotentSubgroup F, ∀ z, g (u * z) = g z)
    (hrep : ∀ z, ∃ (c : ℂ) (y : B.Levi F) (Du : TensorDatum μK h),
      gValue σ s' g z = c • rightShift y Du.toFun)
    {c₁ : Langlands.GeneralLinear N F} (hc₁ : c₁ ∈ B.unipotentSubgroup F)
    (hc₁' : weylRepresentative F B σ * c₁ * (weylRepresentative F B σ)⁻¹ ∈
      (permutedShape B σ).unipotentSubgroup F) (z : Langlands.GeneralLinear N F) :
    coefficientFunction κ σ s s' x E f g (c₁ * z) = coefficientFunction κ σ s s' x E f g z := by
  obtain ⟨c, y, Du, ha⟩ := hrep z
  have hg' : gValue σ s' g (c₁ * z) = gValue σ s' g z := by
    unfold gValue
    rw [show weylRepresentative F B σ * (c₁ * z) =
      (weylRepresentative F B σ * c₁ * (weylRepresentative F B σ)⁻¹) *
        (weylRepresentative F B σ * z) by group, slice_unipotent_mul s' hgU hc₁']
  rw [coefficientFunction_eq κ σ s s' hii x E hf hexp (c₁ * z) Du c y (hg'.trans ha),
    coefficientFunction_eq κ σ s s' hii x E hf hexp z Du c y ha, slice_unipotent_mul s hf hc₁]

include hii hexp hf in
/-- **Covariance under the Levi**, with the modulus of the common radical. -/
theorem coefficientFunction_levi_mul
    (hgU : ∀ u ∈ (permutedShape B σ).unipotentSubgroup F, ∀ z, g (u * z) = g z)
    (hrep : ∀ z, ∃ (c : ℂ) (y : B.Levi F) (Du : TensorDatum μK h),
      gValue σ (permutedParameter σ fun i => -star (s i)) g z = c • rightShift y Du.toFun)
    (m : B.Levi F) (z : Langlands.GeneralLinear N F) :
    coefficientFunction κ σ s (permutedParameter σ fun i => -star (s i)) x E f g
        (B.leviEmbedding F m * z) =
      ((commonRadicalModulus B σ m : ℝ) : ℂ) *
        coefficientFunction κ σ s (permutedParameter σ fun i => -star (s i)) x E f g z := by
  obtain ⟨c, y, Du, ha⟩ := hrep z
  have hg' : gValue σ (permutedParameter σ fun i => -star (s i)) g (B.leviEmbedding F m * z) =
      (inducingCharacter (permutedShape B σ) (permutedParameter σ fun i => -star (s i))
        (permutedLevi B σ m) * c) • rightShift (m * y) Du.toFun := by
    have e : weylRepresentative F B σ * (B.leviEmbedding F m * z) =
        (permutedShape B σ).leviEmbedding F (permutedLevi B σ m) *
          (weylRepresentative F B σ * z) := by
      rw [← weylRepresentative_conj_permutedLevi]
      group
    unfold gValue
    rw [e, slice_levi_mul _ hgU]
    change inducingCharacter (permutedShape B σ) (permutedParameter σ fun i => -star (s i))
        (permutedLevi B σ m) •
      rightShift m (gValue σ (permutedParameter σ fun i => -star (s i)) g z) = _
    rw [ha, rightShift_smul, rightShift_rightShift, smul_smul]
  rw [coefficientFunction_eq κ σ s _ hii x E hf hexp _ Du _ (m * y) hg',
    coefficientFunction_eq κ σ s _ hii x E hf hexp z Du c y ha, slice_levi_mul s hf,
    rightShift_smul, rightShift_rightShift, TensorDatum.eval_smul,
    show (m * y)⁻¹ * m = y⁻¹ by group, map_mul, ← conj_inducingCharacter_mul B σ s m]
  ring

include hii hexp hf in
/-- **Evaluation through the value of `g`.** -/
theorem coefficientFunction_of_gValue_eq {z : Langlands.GeneralLinear N F} {Du : TensorDatum μK h}
    (hz : gValue σ s' g z = Du.toFun) :
    coefficientFunction κ σ s s' x E f g z = Du.eval (slice B s f z) := by
  rw [coefficientFunction_eq κ σ s s' hii x E hf hexp z Du 1 1
    (by rw [hz, rightShift_one, one_smul]), inv_one, rightShift_one, map_one, one_mul]

include hii hexp hf in
/-- **Evaluation through the value of `f`.** -/
theorem coefficientFunction_of_slice_eq
    (hrep : ∀ z, ∃ (c : ℂ) (y : B.Levi F) (Du : TensorDatum μK h),
      gValue σ s' g z = c • rightShift y Du.toFun)
    {z : Langlands.GeneralLinear N F} {Df : TensorDatum μK h} (hz : slice B s f z = Df.toFun) :
    coefficientFunction κ σ s s' x E f g z = starRingEnd ℂ (Df.eval (gValue σ s' g z)) := by
  obtain ⟨c, y, Du, ha⟩ := hrep z
  have hp := TensorDatum.pairing_eq (b := slice B s f z) hii Du c y ha Df 1 1
    (by rw [hz, rightShift_one, one_smul])
  rw [coefficientFunction_eq κ σ s s' hii x E hf hexp z Du c y ha, ← hp, inv_one, rightShift_one,
    one_mul]

end Coefficient

end Langlands.NormalizedIntertwining.Archimedean
