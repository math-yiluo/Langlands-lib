import Langlands.GroupScheme.Rational.NormOneTorsionAffinePoints
import Langlands.ClassFieldTheory.Global.TensorUnitNorm
import Mathlib.FieldTheory.Galois.Infinite

/-! # Points of the norm-one torus as tensor units, and its Kummer classes -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.WeilGm

open Langlands.Algebra Langlands.ClassFieldTheory.Global.TensorUnitShapiro

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Points

variable {F B : Type u} [Field F] [Field B] [Algebra F B] [FiniteDimensional F B]

local notation "A" => CommRingCat.of F

/-- On an affine test, the norm-one inclusion followed by the tensor-unit equivalence. -/
def normOneUnitMap (R : CommAlgCat.{u} A) : (normOne A B).affinePoints R →* (B ⊗[F] R)ˣ :=
  (affineUnitsEquiv A B R).toMonoidHom.comp ((normOne A B).affinePointsTarget (normOneι A B) R)

theorem normOneUnitMap_injective (R : CommAlgCat.{u} A) :
    Function.Injective (normOneUnitMap (B := B) R) := by
  intro x y h
  have he := (affineUnitsEquiv A B R).injective h
  change x ≫ (normOneι A B).hom.hom = y ≫ (normOneι A B).hom.hom at he
  exact (cancel_mono (kernelι (norm A B)).hom.hom).mp he

theorem tensorNormUnits_normOneUnitMap (R : CommAlgCat.{u} A) (x : (normOne A B).affinePoints R) :
    tensorNormUnits F B R (normOneUnitMap R x) = 1 := by
  change tensorNormUnits F B R
    (affineUnitsEquiv A B R ((normOne A B).affinePointsTarget (normOneι A B) R x)) = 1
  rw [← norm_affineUnits]
  have hker := (kernelPointsEquiv (norm A B) ((algSpec A).obj (op R)) x).property
  change (normOne A B).affinePointsTarget (normOneι A B) R x ≫ (norm A B).hom.hom = 1 at hker
  rw [hker, map_one]

theorem exists_normOneUnitMap_eq (R : CommAlgCat.{u} A) (t : (B ⊗[F] R)ˣ)
    (ht : tensorNormUnits F B R t = 1) : ∃ x, normOneUnitMap R x = t := by
  let q := affineUnitsEquiv A B R
  let v := q.symm t
  have hv : v ≫ (norm A B).hom.hom = 1 := by
    apply (Gm.affinePointsEquiv ((algSpec A).obj (op R)).hom).injective
    rw [norm_affineUnits, map_one, show q v = t from q.apply_symm_apply _]
    exact ht
  let k := kernelPointsEquiv (norm A B) ((algSpec A).obj (op R))
  have hy : k.symm ⟨v, hv⟩ ≫ (kernelι (norm A B)).hom.hom = v :=
    congrArg Subtype.val (k.apply_symm_apply ⟨v, hv⟩)
  refine ⟨k.symm ⟨v, hv⟩, ?_⟩
  change q (k.symm ⟨v, hv⟩ ≫ (kernelι (norm A B)).hom.hom) = t
  rw [hy]
  exact q.apply_symm_apply _

/-- The tensor-unit map is compatible with every change of affine coefficients. -/
theorem normOneUnitMap_naturality {R R' : CommAlgCat.{u} A} (g : R ⟶ R')
    (x : (normOne A B).affinePoints R) :
    normOneUnitMap R' ((normOne A B).affinePointMap g x) =
      Units.map (Algebra.TensorProduct.lTensor (S := B) B g.hom).toMonoidHom
        (normOneUnitMap R x) := by
  change affineUnitsEquiv A B R' (((algSpec A).map g.op ≫ x) ≫ (normOneι A B).hom.hom) = _
  rw [Category.assoc, affineUnitsEquiv_naturality]
  rfl

end Points

section Galois

variable {F B K : Type u} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]

/-- The Galois action on norm-one points is the action on the right tensor factor. -/
theorem normOneUnitMap_smul [FiniteDimensional F B] (σ : K ≃ₐ[F] K)
    (x : (normOne (CommRingCat.of F) B).affinePoints (CommAlgCat.of F K)) :
    normOneUnitMap _ (σ • x) = tensorAction F B K σ (normOneUnitMap _ x) :=
  normOneUnitMap_naturality (CommAlgCat.ofHom σ.toAlgHom) x

/-- Galois descent for `B ⊗[F] K`: a tensor fixed by every automorphism of `K/F` acting on the
second factor is a pure tensor `b ⊗ 1`. -/
theorem exists_tmul_one_of_fixed [FiniteDimensional F B] [IsGalois F K] (y : B ⊗[F] K)
    (h : ∀ σ : K ≃ₐ[F] K, Algebra.TensorProduct.lTensor (S := B) B σ.toAlgHom y = y) :
    ∃ b : B, b ⊗ₜ[F] (1 : K) = y := by
  classical
  let β := Module.finBasis F B
  let c (i : Fin (Module.finrank F B)) : B ⊗[F] K →ₗ[F] K :=
    (TensorProduct.lid F K).toLinearMap ∘ₗ LinearMap.rTensor K (β.coord i)
  have hc_tmul (i : Fin (Module.finrank F B)) (b : B) (k : K) :
      c i (b ⊗ₜ[F] k) = β.coord i b • k := by
    simp [c]
  have hsum : ∀ y : B ⊗[F] K, y = ∑ i, β i ⊗ₜ[F] c i y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b k =>
      simp only [hc_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        ← TensorProduct.sum_tmul, Module.Basis.coord_apply, Module.Basis.sum_repr]
    | add y z hy hz =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      rw [← hy, ← hz]
  have hcσ (i : Fin (Module.finrank F B)) (σ : K ≃ₐ[F] K) (y : B ⊗[F] K) :
      c i (Algebra.TensorProduct.lTensor (S := B) B σ.toAlgHom y) = σ (c i y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b k =>
      change c i (b ⊗ₜ[F] σ k) = σ (c i (b ⊗ₜ[F] k))
      rw [hc_tmul, hc_tmul, map_smul]
    | add y z hy hz => simp only [map_add, hy, hz]
  have hfix (i : Fin (Module.finrank F B)) : c i y ∈ (⊥ : IntermediateField F K) :=
    (InfiniteGalois.mem_bot_iff_fixed (c i y)).mpr fun σ => by rw [← hcσ, h σ]
  choose d hd using fun i => IntermediateField.mem_bot.mp (hfix i)
  refine ⟨∑ i, d i • β i, ?_⟩
  rw [TensorProduct.sum_tmul, hsum y]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.smul_tmul, ← hd i, Algebra.algebraMap_eq_smul_one]

/-- Galois descent for units of `B ⊗[F] K`. -/
theorem exists_leftTensorUnit_eq_of_fixed [FiniteDimensional F B] [IsGalois F K]
    (x : (B ⊗[F] K)ˣ) (h : ∀ σ : K ≃ₐ[F] K, tensorAction F B K σ x = x) :
    ∃ b : Bˣ, leftTensorUnit b = x := by
  obtain ⟨b, hb⟩ := exists_tmul_one_of_fixed (x : B ⊗[F] K) (fun σ => congrArg Units.val (h σ))
  have hb₀ : b ≠ 0 := by
    intro he
    apply x.ne_zero
    rw [← hb, he, TensorProduct.zero_tmul]
  exact ⟨Units.mk0 b hb₀, Units.ext hb⟩

theorem leftTensorUnit_injective :
    Function.Injective (leftTensorUnit (F := F) (B := B) (L := K)) :=
  Units.map_injective (Algebra.TensorProduct.includeLeft_injective (S := F)
    (algebraMap F K).injective)

/-- A Galois-fixed square root of `1` in `(B ⊗[F] K)ˣ` other than `1` is `-1`. -/
theorem eq_neg_one_of_fixed [FiniteDimensional F B] [IsGalois F K] (ζ : (B ⊗[F] K)ˣ)
    (h : ∀ σ : K ≃ₐ[F] K, tensorAction F B K σ ζ = ζ) (hsq : ζ ^ 2 = 1) (hne : ζ ≠ 1) :
    ζ = -1 := by
  obtain ⟨b, rfl⟩ := exists_leftTensorUnit_eq_of_fixed ζ h
  have hb2 : b ^ 2 = 1 := leftTensorUnit_injective (by rw [map_pow, hsq, map_one])
  have hb1 : b ≠ 1 := by
    rintro rfl
    exact hne (map_one _)
  have hb : (b : B) = -1 := by
    have h' : (b : B) * b = 1 := by
      rw [← Units.val_mul, ← pow_two, hb2, Units.val_one]
    rcases mul_self_eq_one_iff.mp h' with h1 | h1
    · exact absurd (Units.ext h1) hb1
    · exact h1
  apply Units.ext
  change (b : B) ⊗ₜ[F] (1 : K) = -1
  rw [hb, TensorProduct.neg_tmul]
  rfl

/-- The unit `1 ⊗ s` of `B ⊗[F] K` for `s ∈ K^×`. -/
def rightTensorUnit : Kˣ →* (B ⊗[F] K)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : K →ₐ[F] B ⊗[F] K).toMonoidHom

theorem tensorAction_rightTensorUnit (σ : K ≃ₐ[F] K) (s : Kˣ) :
    tensorAction F B K σ (rightTensorUnit s) = rightTensorUnit (Units.map σ.toMonoidHom s) := by
  apply Units.ext
  rfl

end Galois

section Kummer

variable {F B K : Type u} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [FiniteDimensional F B] [IsGalois F K]

/-- **Kummer classes in `B¹`, norm case.** If `ρ² = a` with `a ∈ N(B^×)`, then the cocycle
`σ ↦ (1 ⊗ ρ) σ(1 ⊗ ρ)⁻¹` of `Γ` in the norm-one units of `B ⊗[F] K` is the coboundary of a
norm-one unit `t`. -/
theorem exists_kummer_coboundary (hB : Module.finrank F B = 2) (a : Fˣ) (ρ : Kˣ)
    (hρ : ρ ^ 2 = Units.map (algebraMap F K).toMonoidHom a)
    (ha : a ∈ (Units.map (Algebra.norm F : B →* F)).range) :
    ∃ t : (B ⊗[F] K)ˣ, tensorNormUnits F B K t = 1 ∧ ∀ σ : K ≃ₐ[F] K,
      rightTensorUnit ρ * (tensorAction F B K σ (rightTensorUnit ρ))⁻¹ =
        t⁻¹ * tensorAction F B K σ t := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨leftTensorUnit u * (rightTensorUnit ρ)⁻¹, ?_, fun σ => ?_⟩
  · rw [map_mul, map_inv, tensorNormUnits_left, rightTensorUnit, tensorNormUnits_scalar, hB, hρ]
    change Units.map (algebraMap F K).toMonoidHom (Units.map (Algebra.norm F : B →* F) u) *
      _ = 1
    rw [hu, mul_inv_eq_one]
  · rw [map_mul, map_inv, tensorAction_leftTensorUnit]
    group

/-- **Kummer classes in `B¹`, converse.** If the cocycle `σ ↦ (1 ⊗ ρ) σ(1 ⊗ ρ)⁻¹` with
`ρ² = a` is the coboundary of a norm-one unit, then `a ∈ N(B^×)`. -/
theorem mem_range_norm_of_kummer_coboundary (hB : Module.finrank F B = 2) (a : Fˣ) (ρ : Kˣ)
    (hρ : ρ ^ 2 = Units.map (algebraMap F K).toMonoidHom a) (t : (B ⊗[F] K)ˣ)
    (ht : tensorNormUnits F B K t = 1)
    (hσ : ∀ σ : K ≃ₐ[F] K, rightTensorUnit ρ * (tensorAction F B K σ (rightTensorUnit ρ))⁻¹ =
      t⁻¹ * tensorAction F B K σ t) :
    a ∈ (Units.map (Algebra.norm F : B →* F)).range := by
  have hfix : ∀ σ : K ≃ₐ[F] K, tensorAction F B K σ (t * rightTensorUnit ρ) =
      t * rightTensorUnit ρ := by
    intro σ
    have h := hσ σ
    rw [map_mul]
    calc tensorAction F B K σ t * tensorAction F B K σ (rightTensorUnit ρ)
        = t * (t⁻¹ * tensorAction F B K σ t) * tensorAction F B K σ (rightTensorUnit ρ) := by
          group
      _ = t * (rightTensorUnit ρ * (tensorAction F B K σ (rightTensorUnit ρ))⁻¹) *
          tensorAction F B K σ (rightTensorUnit ρ) := by rw [h]
      _ = t * rightTensorUnit ρ := by group
  obtain ⟨u, hu⟩ := exists_leftTensorUnit_eq_of_fixed _ hfix
  refine ⟨u, Units.map_injective (f := (algebraMap F K).toMonoidHom)
    (algebraMap F K).injective ?_⟩
  have hN := congrArg (tensorNormUnits F B K) hu
  rw [tensorNormUnits_left, map_mul, ht, one_mul, rightTensorUnit, tensorNormUnits_scalar, hB,
    hρ] at hN
  exact hN

end Kummer

end Langlands.GroupScheme.WeilGm
