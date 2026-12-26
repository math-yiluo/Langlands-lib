import Langlands.Endoscopy.Weighted.HenselianTorusConjugator
import Langlands.Endoscopy.Weighted.HenselianWeylLift
import Langlands.Endoscopy.Weighted.GeometricFixedCosetProof
import Langlands.Galois.Local.SeparableHenselian
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof

/-! # Conjugating two maximal tori of an integral model over the unramified integers -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalGalois.Separable

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance unramifiedTorusIntegersAlgebra : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger (vR := ValuativeRel.valuation F)
    (vA := fixedFieldValuation F)

local instance unramifiedTorusIntegersScalarTower :
    IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger (vR := ValuativeRel.valuation F)
    (vA := fixedFieldValuation F)

/-- **Conjugacy of maximal tori over the unramified integers.** Two closed fibrewise maximal
relative tori of a reductive group scheme over `𝒪[F]` are conjugate by a point with values in the
integers of the maximal unramified extension `F^nr`: conjugation by its image in the separable
closure carries the geometric points of the first torus onto those of the second. -/
theorem exists_unramifiedPoint_conj_torus_iff
    {𝒢 : GroupScheme (Spec (CommRingCat.of ↥𝒪[F]))} (h𝒢 : IsReductive 𝒢)
    {T₁ T₂ : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))} (i₁ : T₁.toGrp ⟶ 𝒢)
    (i₂ : T₂.toGrp ⟶ 𝒢) (hT₁ : RelativeTorus.IsTorus T₁.toGrp) (hm₁ : IsFibrewiseMaximalTorus i₁)
    (hT₂ : RelativeTorus.IsTorus T₂.toGrp) (hm₂ : IsFibrewiseMaximalTorus i₂) :
    ∃ g : Lie.AffinePoints 𝒢 (fixedFieldIntegers F),
      ∀ x : Lie.AffinePoints 𝒢 (SeparableClosure F),
        (∃ y : Lie.AffinePoints T₁.toGrp (SeparableClosure F), x = y ≫ i₁.hom.hom) ↔
        ∃ y : Lie.AffinePoints T₂.toGrp (SeparableClosure F),
          Lie.affineMap 𝒢 (unramifiedIntegersToSepClosure F) g * x *
            (Lie.affineMap 𝒢 (unramifiedIntegersToSepClosure F) g)⁻¹ = y ≫ i₂.hom.hom := by
  let O := fixedFieldIntegers F
  let A := SeparableClosure F
  let b : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of ↥𝒪[F]) := Spec.algebraMap ↥𝒪[F] O
  let : HenselianLocalRing O := fixedFieldIntegersIsHenselian F
  let : Algebra 𝓀[F] (IsLocalRing.ResidueField O) := (residueToFixedField F).toAlgebra
  have : IsAlgClosed (IsLocalRing.ResidueField O) := (fixedFieldResidueIsAlgClosure F).isAlgClosed
  let : Algebra O A := (unramifiedIntegersToSepClosure F).toAlgebra
  have : IsScalarTower ↥𝒪[F] O A := IsScalarTower.of_algHom (unramifiedIntegersToSepClosure F)
  have hφ : IsScalarTower.toAlgHom ↥𝒪[F] O A = unramifiedIntegersToSepClosure F :=
    AlgHom.ext fun _ => rfl
  have : Smooth 𝒢.X.hom := h𝒢.smooth
  have : IsAffineHom 𝒢.X.hom := h𝒢.isAffineHom
  obtain ⟨g, hg⟩ := exists_affinePoint_conj_torus_iff (h𝒢.baseChange b)
    (T₁ := (CommGroupScheme.baseChange b).obj T₁) (T₂ := (CommGroupScheme.baseChange b).obj T₂)
    ((GroupScheme.baseChange b).map i₁) ((GroupScheme.baseChange b).map i₂)
    (hT₁.baseChange b) (hm₁.baseChange b) (hT₂.baseChange b) (hm₂.baseChange b)
  refine ⟨forgetBaseChangeMulEquiv 𝒢 g, fun x => ?_⟩
  rw [← hφ]
  exact forgetBaseChangeMulEquiv_conj_iff (C := ↥𝒪[F]) (D := O) (A := A) 𝒢 i₁ i₂ g (hg A) x

/-- **Lifting Weyl elements to the unramified integers.** Let `i₁` be a closed fibrewise
maximal relative torus of a reductive group scheme over `𝒪[F]`, with `F` of characteristic
zero. Every geometric point `c` normalizing the geometric points of the torus acts on them as
the image of a point with values in the integers of the maximal unramified extension. -/
theorem exists_unramifiedPoint_conj_eq_of_normalizes [CharZero F]
    {𝒢 : GroupScheme (Spec (CommRingCat.of ↥𝒪[F]))} (h𝒢 : IsReductive 𝒢)
    {T₁ : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))} (i₁ : T₁.toGrp ⟶ 𝒢)
    (hT₁ : RelativeTorus.IsTorus T₁.toGrp) (hc₁ : IsClosedSubgroup i₁)
    (hm₁ : IsFibrewiseMaximalTorus i₁) (c : Lie.AffinePoints 𝒢 (SeparableClosure F))
    (hc : ∀ x : Lie.AffinePoints 𝒢 (SeparableClosure F),
      (∃ y : Lie.AffinePoints T₁.toGrp (SeparableClosure F), x = y ≫ i₁.hom.hom) ↔
        ∃ y : Lie.AffinePoints T₁.toGrp (SeparableClosure F), c * x * c⁻¹ = y ≫ i₁.hom.hom) :
    ∃ n : Lie.AffinePoints 𝒢 (fixedFieldIntegers F),
      ∀ y : Lie.AffinePoints T₁.toGrp (SeparableClosure F),
        Lie.affineMap 𝒢 (unramifiedIntegersToSepClosure F) n * (y ≫ i₁.hom.hom) *
            (Lie.affineMap 𝒢 (unramifiedIntegersToSepClosure F) n)⁻¹ =
          c * (y ≫ i₁.hom.hom) * c⁻¹ := by
  let O := fixedFieldIntegers F
  let A := SeparableClosure F
  let b : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of ↥𝒪[F]) := Spec.algebraMap ↥𝒪[F] O
  let : HenselianLocalRing O := fixedFieldIntegersIsHenselian F
  let : Algebra 𝓀[F] (IsLocalRing.ResidueField O) := (residueToFixedField F).toAlgebra
  have : IsAlgClosed (IsLocalRing.ResidueField O) := (fixedFieldResidueIsAlgClosure F).isAlgClosed
  let : Algebra O A := (unramifiedIntegersToSepClosure F).toAlgebra
  have : IsScalarTower ↥𝒪[F] O A := IsScalarTower.of_algHom (unramifiedIntegersToSepClosure F)
  have hφ : IsScalarTower.toAlgHom ↥𝒪[F] O A = unramifiedIntegersToSepClosure F :=
    AlgHom.ext fun _ => rfl
  have : Infinite F := Infinite.of_injective (fun k : ℕ => (k : F)) Nat.cast_injective
  have : Infinite A := Infinite.of_injective (algebraMap F A) (algebraMap F A).injective
  have : Smooth 𝒢.X.hom := h𝒢.smooth
  have : IsAffineHom 𝒢.X.hom := h𝒢.isAffineHom
  obtain ⟨n, hn⟩ := exists_affinePoint_conj_eq_of_normalizes (h𝒢.baseChange b)
    (T₁ := (CommGroupScheme.baseChange b).obj T₁) ((GroupScheme.baseChange b).map i₁)
    (hT₁.baseChange b) (hc₁.baseChange b) (hm₁.baseChange b) A
    ((forgetBaseChangeMulEquiv (C := ↥𝒪[F]) (D := O) (A := A) 𝒢).symm c)
    (forgetBaseChangeMulEquiv_symm_normalizes (C := ↥𝒪[F]) (D := O) (A := A) i₁ c hc)
  refine ⟨forgetBaseChangeMulEquiv 𝒢 n, fun y => ?_⟩
  rw [← hφ]
  have h := forgetBaseChangeMulEquiv_conj_eq (C := ↥𝒪[F]) (D := O) (A := A) i₁ _ n hn y
  rwa [MulEquiv.apply_symm_apply] at h

end Langlands.Endoscopy.Weighted
