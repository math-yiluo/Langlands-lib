import Langlands.Geometry.Building.TameDescent.FiniteUnramifiedApartmentComparison
import Langlands.Geometry.Building.TameDescent.FiniteUnramifiedDescentMetric
import Langlands.Geometry.Building.TameDescent.FiniteUnramifiedTorusUnits
import Langlands.Geometry.Building.TameDescent.GaloisActionProof
import Langlands.Geometry.Building.TameDescent.GaloisActionUniquenessProof
import Langlands.Geometry.Building.TameDescent.UnramifiedApartmentTorusUnits

/-! # Descent along a finite unramified Galois extension -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- The finite unramified descent embedding, with valuation scale one. -/
theorem unramifiedFiniteBuildingDescent :
    UnramifiedFiniteBuildingDescentStatement.{u} := by
  intro 𝔅 h𝔅 hdesc F _ _ _ _ l _ _ _ _ _ _ _ hval hindex G _ hG ρ hρ
  let j : l →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let jK := hindex.inertiaFixedFieldEmbedding j
  let : Algebra l (SeparableClosure F) := j.toRingHom.toAlgebra
  let finiteAlgebra : Algebra l (inertiaFixedField F) := jK.toRingHom.toAlgebra
  let : IsScalarTower F l (SeparableClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  let : IsScalarTower F l (inertiaFixedField F) :=
    IsScalarTower.of_algebraMap_eq fun x => (jK.commutes x).symm
  let : IsScalarTower l (inertiaFixedField F) (SeparableClosure F) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e := hindex.inertiaFixedFieldEquiv
  let upperAlgebra : Algebra (inertiaFixedField l) (inertiaFixedField F) :=
    e.toAlgHom.toRingHom.toAlgebra
  let : @IsScalarTower l (inertiaFixedField l) (inertiaFixedField F)
      inferInstance upperAlgebra.toSMul finiteAlgebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (S := inertiaFixedField l) (A := inertiaFixedField F)
      fun x => (e.commutes x).symm
  have he (z : inertiaFixedField l) : algebraMap (inertiaFixedField l) (inertiaFixedField F) z =
      e z := rfl
  let G' := baseChanged F l G
  let hG' := isConnectedReductive_baseChanged F l G hG
  let D := 𝔅.datum F G hG
  let D' := 𝔅.datum l G' hG'
  obtain ⟨P⟩ : Nonempty D.UnramifiedFixedBuildingData :=
    (hdesc F G hG).nonempty_fixedBuildingData
  obtain ⟨Q⟩ : Nonempty D'.UnramifiedFixedBuildingData :=
    (hdesc l G' hG').nonempty_fixedBuildingData
  obtain ⟨C⟩ := KPBuildingDatum.nonempty_upperBuildingComparison P Q e he hindex
  obtain ⟨b, hb, hinj, heq⟩ := C.exists_embedding e he
  obtain ⟨a, ha⟩ := galoisBuildingAction 𝔅 h𝔅 F l hval G hG
  have haction := galoisBuildingActionUniqueness 𝔅 h𝔅 F l hval G hG a ρ ha hρ
  have hagree (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
      (y : 𝔅.baseChangeBuilding F l G hG) :
      C.equiv (Q.emb (ρ (AlgEquiv.restrictNormalHom l σ) y)) =
        P.coeff.action σ (C.equiv (Q.emb y)) := by
    rw [← haction]
    exact C.equiv_emb_action h𝔅 e he ha σ y
  have hrange := C.range_embedding_eq_fixed hagree hb
  refine ⟨b, ⟨hinj, heq, hrange, ?_, C.metric_comparison h𝔅 e he hagree hinj heq hrange⟩⟩
  let x₀ : D.base.Apartment := Classical.choice inferInstance
  have hfix := P.units_fix_emb_apartment x₀
  rw [← hb (D.base.apartmentMap x₀)] at hfix
  obtain ⟨h, f, c, hf, hc, hlin⟩ := C.exists_affine_apartment (h𝔅 l G' hG').groupAxioms
    hindex b hb heq x₀ (C.units_fix_of_equiv e he hindex hfix)
  intro g
  refine ⟨rationalExtend F l G g * h, f, c, ?_, ?_, ?_⟩
  · rw [innerIso_mul_hom, reassoc_of% hf]
  · intro x
    rw [D'.base.toValuationBuildingData.translatedApartmentMap_mul]
    change b (g • D.base.apartmentMap x) = _
    rw [heq, hc]
  · simpa only [Nat.cast_one, one_smul] using hlin

end Langlands.Geometry.Building
