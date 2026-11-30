import Langlands.Geometry.Building.SU3Regression.DepthZeroStatements
import Langlands.Geometry.Building.SU3Regression.CentralizerUnits
import Langlands.Geometry.Building.DepthZero.ChamberCentralizerIndex

/-!
# The orders of the chamber quotients of the quasi-split `SU_3`

Proof of `SU3ChamberQuotientOrderStatement`: at a chamber `C`, `#Ḡ_C(𝓀) = q² - 1` if `E/F` is
unramified and `q - 1` if `E/F` is ramified.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels Langlands.ClassFieldTheory.Local

namespace Langlands.Geometry.Building

/-- **Chamber quotients of `SU_3`.** `#Ḡ_C(𝓀) = q² - 1` if `E/F` is unramified and `q - 1` if
`E/F` is ramified. -/
theorem su3ChamberQuotientOrder : SU3ChamberQuotientOrderStatement.{u} := by
  intro F _ _ _ _ E _ _ _ _ H w hw D hD
  -- The residue characteristic.
  have hp : (ringChar 𝓀[F]).Prime := CharP.char_is_prime 𝓀[F] (ringChar 𝓀[F])
  have hpF : ((ringChar 𝓀[F] : ℕ) : 𝓀[F]) = 0 := ringChar.Nat.cast_ringChar
  -- `Z(F) ≅ Eˣ`, carrying `Z(F)^0` onto the units with integral unit norm.
  obtain ⟨φ, hφ⟩ := exists_centralizerZero_eq_comap_normIntegerUnits
    D.base.toValuationBuildingData D.base.zeroDatum
  have hZ : D.base.centralizerZero =
      (normIntegerUnits F E).comap (φ : rationalPoints D.base.centralizer.Z →* Eˣ) := hφ
  -- At a chamber, `#Ḡ_C(𝓀)` is the index `[U : φ(N) ∩ U]` of a subgroup `φ(N)` of `Eˣ`.
  have key : ∀ C : BuildingFacet D.base.toValuationBuildingData, D.base.IsChamber C.val →
      ∃ N : Subgroup Eˣ, Nat.card (D.reductiveQuotientPoints C) =
          N.relIndex (normIntegerUnits F E) ∧
        ¬ ringChar 𝓀[F] ∣ N.relIndex (normIntegerUnits F E) ∧
        ∀ x ∈ N, ∀ m : ℕ, m.Coprime (ringChar 𝓀[F]) → x ^ m = 1 → x = 1 := by
    intro C hC
    obtain ⟨N, hcard, hidx, htor⟩ :=
      KPBuildingDatum.exists_card_reductiveQuotientPoints_chamber_eq_relIndex_of_noTorsion hD C hC
    have hmap : N.relIndex D.base.centralizerZero =
        (N.map (φ : rationalPoints D.base.centralizer.Z →* Eˣ)).relIndex
          (normIntegerUnits F E) := by
      have hinj : Function.Injective (φ : rationalPoints D.base.centralizer.Z →* Eˣ) :=
        φ.injective
      rw [← Subgroup.relIndex_map_map_of_injective N D.base.centralizerZero hinj, hZ,
        Subgroup.map_comap_eq_self_of_surjective φ.surjective]
    refine ⟨N.map (φ : rationalPoints D.base.centralizer.Z →* Eˣ), hmap ▸ hcard, hmap ▸ hidx, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ m hm hzm
    have hz1 : z ^ m = 1 := φ.injective (by rw [map_pow, map_one]; exact hzm)
    rw [htor z hz m hm hz1]
    exact map_one _
  constructor
  · intro hunr C hC
    obtain ⟨N, hcard, hidx, htor⟩ := key C hC
    rw [hcard]
    refine (relIndex_normIntegerUnits_of_noTorsion F E hp hpF N hidx htor).1 fun z => ?_
    rw [← fieldOrderUnits_toAdd_eq_normalizedUnitOrder]
    exact hunr z
  · intro hram C hC
    obtain ⟨N, hcard, hidx, htor⟩ := key C hC
    rw [hcard]
    refine (relIndex_normIntegerUnits_of_noTorsion F E hp hpF N hidx htor).2 ?_
    obtain ⟨z, hz⟩ := hram
    refine ⟨z, ?_⟩
    rw [← fieldOrderUnits_toAdd_eq_normalizedUnitOrder]
    exact hz

end Langlands.Geometry.Building
