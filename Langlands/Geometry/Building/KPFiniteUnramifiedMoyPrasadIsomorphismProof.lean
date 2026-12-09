import Langlands.Geometry.Building.UnramifiedDepth.Finite.FromUpper
import Langlands.Geometry.Building.UnramifiedDepth.Finite.CongruenceGalois

/-! # Finite unramified compatibility of the Moy–Prasad comparison -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

set_option allowUnsafeReducibility true in
attribute [local irreducible] GroupScheme.baseChange rationalExtend GenericLie.baseChangeMap
  MoyPrasadHom.Commutes

private local instance canonicalUpperAffine
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] :
    IsAffineHom (baseChanged k (inertiaFixedField k) H).X.hom :=
  DynamicBaseSmoothConnected.isAffineHom_baseChange (G := H) (baseMap k (inertiaFixedField k))

section CanonicalTower

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [Algebra.IsSeparable F l]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F
local notation "G_K" => baseChanged F K G

private local instance finiteSourceAffine : IsAffineHom (baseChanged F l G).X.hom :=
  DynamicBaseSmoothConnected.isAffineHom_baseChange (G := G) (baseMap F l)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency true in
private theorem compare_over_canonical_tower
    (hIndex : IsRamificationIndex F l 1)
    (P : ParahoricBuildingData G) (Q : ParahoricBuildingData (baseChanged F l G))
    (hG : MoyPrasadModelStatement.{u}) (hP : P.SatisfiesApartmentAxioms) (hQ : Q.SatisfiesApartmentAxioms)
    (h₁ : P.MinimalCongruentCentralizerOrder) (h₂ : Q.MinimalCongruentCentralizerOrder)
    (x : P.Apartment) {r s : ℝ≥0} (hrs : r ≤ s)
    (φ : P.BaseMoyPrasadHom hG hP h₁ x r s)
    (φK : P.unramifiedApartmentLift.2.buildingData.UnramifiedMoyPrasadHom
      P.unramifiedApartmentLift.2.centralizer_isTorus (P.unramifiedApartmentLift.2.e x) r s)
    (hKs : Function.Surjective φK)
    (hKk : let A := P.unramifiedApartmentLift.2
      let J := A.buildingData.minimalCongruentMoyPrasad A.centralizer_isTorus (A.e x)
      φK.ker = (J s).subgroupOf (J r))
    (hGal : ∀ σ : K ≃ₐ[F] K, MoyPrasadHom.Commutes
      (rationalConjugate F K G σ).toMonoidHom (genericLieGaloisMap (F := F) G σ) φK φK)
    (hBase : MoyPrasadHom.Commutes (rationalExtend F K G)
      (GenericLie.baseChangeMap ↥𝒪[F] O K G) φ φK) :
    HasFiniteUnramifiedMoyPrasadComparison hIndex P Q hG hP hQ h₁ h₂ x r s φ := by
  unfold HasFiniteUnramifiedMoyPrasadComparison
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
  have he (t : inertiaFixedField l) : algebraMap (inertiaFixedField l) (inertiaFixedField F) t =
      e t := rfl
  with_reducible_and_instances
    exact finiteUnramifiedComparison_of_upper (F := F) (l := l) (G := G) P hG hP h₁ x Q hQ h₂
      hrs hIndex he φ φK hKs hKk hGal hBase

end CanonicalTower

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency true in
/-- **KP Theorem 13.5.1 (1), finite unramified compatibility.** Descend one
Galois-equivariant upper homomorphism to the base field. For each finite
unramified extension, compare its upper lift through the common coefficient
tower and descend the pulled-back homomorphism to the finite field. -/
theorem minimalCongruentMoyPrasadFiniteUnramifiedIsomorphism :
    MinimalCongruentMoyPrasadFiniteUnramifiedIsomorphismStatement.{u} := by
  unfold MinimalCongruentMoyPrasadFiniteUnramifiedIsomorphismStatement
  intro F _ _ _ _ G _ P hG hP h₁ x r s hr hrs hAlt
  have hUpper := P.hasGaloisMoyPrasadHom hG hP h₁ x hr hrs hAlt
  obtain ⟨φK, hKs, hKk, hGal⟩ := hUpper
  have hLower := @ParahoricBuildingData.exists_baseMoyPrasadHom_of_galois
    F _ _ _ _ G _ P hG hP h₁ x r s hrs φK
    (by with_reducible_and_instances exact hKs) (by with_reducible_and_instances exact hKk)
    (by with_reducible_and_instances exact hGal)
  obtain ⟨φ, hφs, hφk, hBase⟩ := hLower
  unfold HasMoyPrasadComparisonOverFiniteUnramifiedExtensions
  refine ⟨φ, hφs, hφk, ?_⟩
  intro l _ _ _ _ _ _ _ _ hIndex Q hQ h₂
  with_reducible_and_instances
    exact compare_over_canonical_tower (F := F) (l := l) (G := G)
      hIndex P Q hG hP hQ h₁ h₂ x hrs φ φK hKs hKk hGal hBase

end Langlands.Geometry.Building
