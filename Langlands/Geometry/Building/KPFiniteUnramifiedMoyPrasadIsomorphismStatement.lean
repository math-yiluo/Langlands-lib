import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadIsomorphism
import Langlands.Geometry.Building.KPMoyPrasadCongruenceExistence
import Langlands.Geometry.Building.KPUnramifiedLiftParahoricDescent
import Langlands.Geometry.Building.TameDescent.FiniteUnramifiedInertiaComparison
import Langlands.Geometry.Building.TameDescent.IntegerFieldBuildingComparison
import Langlands.Geometry.Building.TameDescent.UpperGroupComparison

/-! # The Moy–Prasad comparison over a finite unramified extension -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 150000

section Comparison

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "Gₗ" => baseChanged F l G

private local instance : IsAffineHom (Gₗ).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F l))
  infer_instance

/-- Scalar extension on points, expressed in the apartment translated by `q`. -/
def finiteUnramifiedDepthPointMap (q : rationalPoints Gₗ) :
    rationalPoints G →* rationalPoints Gₗ :=
  (MulAut.conj q⁻¹).toMonoidHom.comp (rationalExtend F l G)

/-- The differential of extension on points in the translated apartment coordinates. -/
def finiteUnramifiedDepthLieMap (q : rationalPoints Gₗ) :
    GenericLie ↥𝒪[F] G →+ GenericLie ↥𝒪[l] Gₗ :=
  (GenericLie.map ↥𝒪[l] ((Gₗ).innerIso q⁻¹).hom).toAddMonoidHom.comp
    (GenericLie.baseChangeMap ↥𝒪[F] ↥𝒪[l] l G)

section CommonBuilding

local notation "Kₗ" => inertiaFixedField l
local notation "Kꜰ" => inertiaFixedField F

variable [finiteAlgebra : Algebra l (inertiaFixedField F)] [IsScalarTower F l (inertiaFixedField F)]
  [upperAlgebra : Algebra (inertiaFixedField l) (inertiaFixedField F)]
  [upperTower : @IsScalarTower l (inertiaFixedField l) (inertiaFixedField F)
    inferInstance upperAlgebra.toSMul finiteAlgebra.toSMul]

set_option maxHeartbeats 1200000 in
/-- In the upper chart comparison induced by the coefficient map, the lift of
the translated finite-field point agrees with the lift of the base point. -/
def UnramifiedLiftPointsMatch
    (P : ParahoricBuildingData G) (Q : ParahoricBuildingData Gₗ)
    (x : P.Apartment) (q : rationalPoints Gₗ) (y : Q.Apartment) : Prop :=
  let A := P.unramifiedApartmentLift.2
  let B := Q.unramifiedApartmentLift.2
  let θ := upperGroupPointMap F l Kₗ Kꜰ G
  letI : Mono A.buildingData.i.hom.hom.left :=
    mono_of_isMaximalSplitTorus A.buildingData.isMaximalSplitTorus
  letI : Mono B.buildingData.i.hom.hom.left :=
    mono_of_isMaximalSplitTorus B.buildingData.isMaximalSplitTorus
  ∃ (c : rationalPoints (baseChanged F Kꜰ G))
    (a : B.buildingData.Apartment ≃ᵃ[ℝ] A.buildingData.Apartment)
    (E : B.buildingData.ReducedBuilding ≃ A.buildingData.ReducedBuilding),
    B.buildingData.apartment.IsChartIso A.buildingData.apartment θ c a E ∧
    E (B.buildingMap (q • Q.apartmentMap y)) = A.buildingMap (P.apartmentMap x)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compare a given base-field homomorphism with one over the finite extension.
The apartment points match in the common upper building. Extension in the
translated coordinates preserves and reflects membership at every depth,
and the quotient square commutes. -/
def HasFiniteUnramifiedMoyPrasadComparisonWithTower
    (P : ParahoricBuildingData G) (Q : ParahoricBuildingData Gₗ)
    (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (hQ : Q.SatisfiesApartmentAxioms)
    (h₁ : P.MinimalCongruentCentralizerOrder) (h₂ : Q.MinimalCongruentCentralizerOrder)
    (x : P.Apartment) (r s : ℝ≥0) (φ : P.BaseMoyPrasadHom hG hP h₁ x r s) : Prop :=
  ∃ (q : rationalPoints Gₗ) (y : Q.Apartment),
    let f := finiteUnramifiedDepthPointMap q
    let d := finiteUnramifiedDepthLieMap q
    UnramifiedLiftPointsMatch P Q x q y ∧
    (∀ v : ℝ≥0, ∀ g : rationalPoints G,
      f g ∈ Q.minimalCongruentMoyPrasad h₂ y v ↔ g ∈ P.minimalCongruentMoyPrasad h₁ x v) ∧
    (∀ v : ℝ≥0, ∀ X : GenericLie ↥𝒪[F] G,
      d X ∈ Q.moyPrasadLie hG hQ h₂ y v ↔ X ∈ P.moyPrasadLie hG hP h₁ x v) ∧
    ∃ ψ : Q.BaseMoyPrasadHom hG hQ h₂ y r s,
      Function.Surjective ψ ∧
      ψ.ker = (Q.minimalCongruentMoyPrasad h₂ y s).subgroupOf (Q.minimalCongruentMoyPrasad h₂ y r) ∧
      MoyPrasadHom.Commutes f d φ ψ

end CommonBuilding

set_option maxHeartbeats 1000000 in
/-- Compare using the coefficient tower obtained inside the separable closure of `F`. -/
def HasFiniteUnramifiedMoyPrasadComparison [FiniteDimensional F l] [Algebra.IsSeparable F l]
    (hIndex : IsRamificationIndex F l 1)
    (P : ParahoricBuildingData G) (Q : ParahoricBuildingData Gₗ)
    (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (hQ : Q.SatisfiesApartmentAxioms)
    (h₁ : P.MinimalCongruentCentralizerOrder) (h₂ : Q.MinimalCongruentCentralizerOrder)
    (x : P.Apartment) (r s : ℝ≥0) (φ : P.BaseMoyPrasadHom hG hP h₁ x r s) : Prop := by
  let j : l →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let jK := hIndex.inertiaFixedFieldEmbedding j
  let : Algebra l (SeparableClosure F) := j.toRingHom.toAlgebra
  let finiteAlgebra : Algebra l (inertiaFixedField F) := jK.toRingHom.toAlgebra
  let : IsScalarTower F l (SeparableClosure F) :=
    IsScalarTower.of_algebraMap_eq fun t => (j.commutes t).symm
  let : IsScalarTower F l (inertiaFixedField F) :=
    IsScalarTower.of_algebraMap_eq fun t => (jK.commutes t).symm
  let : IsScalarTower l (inertiaFixedField F) (SeparableClosure F) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e := hIndex.inertiaFixedFieldEquiv
  let upperAlgebra : Algebra (inertiaFixedField l) (inertiaFixedField F) :=
    e.toAlgHom.toRingHom.toAlgebra
  let : @IsScalarTower l (inertiaFixedField l) (inertiaFixedField F)
      inferInstance upperAlgebra.toSMul finiteAlgebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (S := inertiaFixedField l) (A := inertiaFixedField F)
      fun t => (e.commutes t).symm
  exact HasFiniteUnramifiedMoyPrasadComparisonWithTower P Q hG hP hQ h₁ h₂ x r s φ

end Comparison

section FiniteExtensions

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- A single base-field homomorphism has compatible comparisons over all
finite unramified extensions. -/
def HasMoyPrasadComparisonOverFiniteUnramifiedExtensions
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h₁ : P.MinimalCongruentCentralizerOrder)
    (x : P.Apartment) (r s : ℝ≥0) : Prop :=
  let J := P.minimalCongruentMoyPrasad h₁ x
  let V := P.moyPrasadLie hG hP h₁ x
  ∃ φ : MoyPrasadHom (J r) (V r).toAddSubgroup (V s).toAddSubgroup,
    Function.Surjective φ ∧ φ.ker = (J s).subgroupOf (J r) ∧
    ∀ (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
      [Algebra F l] [FiniteDimensional F l] [Algebra.IsSeparable F l],
      IsValuationExtension F l → ∀ (hIndex : IsRamificationIndex F l 1),
      ∀ (Q : ParahoricBuildingData (baseChanged F l G))
        (hQ : Q.SatisfiesApartmentAxioms) (h₂ : Q.MinimalCongruentCentralizerOrder),
        HasFiniteUnramifiedMoyPrasadComparison hIndex P Q hG hP hQ h₁ h₂ x r s φ

end FiniteExtensions

/-- **Compatibility of KP Theorem 13.5.1 (1) with a finite unramified
extension.** The comparison is for the minimal congruent depth groups
and their model Lie lattices over `F` and over `l`. -/
def MinimalCongruentMoyPrasadFiniteUnramifiedIsomorphismStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h₁ : P.MinimalCongruentCentralizerOrder)
    (x : P.Apartment) (r s : ℝ≥0), 0 < r → r ≤ s → MoyPrasadAlternative F G r s →
    HasMoyPrasadComparisonOverFiniteUnramifiedExtensions P hG hP h₁ x r s

end Langlands.Geometry.Building
