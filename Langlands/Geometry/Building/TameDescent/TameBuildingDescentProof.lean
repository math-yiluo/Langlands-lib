import Langlands.Geometry.Building.TameDescent.BuildingDescentProof
import Langlands.Geometry.Building.TameDescent.FiniteUnramifiedBuildingDescentProof
import Langlands.Geometry.Building.TameDescent.FixedPointMetric
import Langlands.Geometry.Building.TameDescent.GaloisActionProof
import Langlands.Geometry.Building.TameDescent.GaloisActionUniquenessProof
import Langlands.Geometry.Building.TameDescent.InvariantMetric
import Langlands.Geometry.Building.TameDescent.RamificationTower
import Langlands.Geometry.Building.TameDescent.TowerApartments

/-! # Tame descent through the inertia fixed field

`tameBuildingDescent` proves `TameBuildingDescentStatement` (Kaletha–Prasad, Theorem 12.9.2).
For a tamely ramified finite Galois extension `L / F` with inertia fixed field `U`, the
unramified finite case `unramifiedFiniteBuildingDescent` for `U / F` and the totally ramified
case `totallyRamifiedTameBuildingDescent` for `L / U` are composed; Galois action existence
and uniqueness identify the action on the upper building with the restriction of the given one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped Langlands.GaloisCohomology.Local.IntermediateFieldStructure

namespace Langlands.Geometry.Building

/-- Kaletha–Prasad, Theorem 12.9.2: for a tamely ramified finite Galois extension `L / F`, the
composite of the unramified descent embedding over the inertia fixed field `U` and the totally
ramified descent embedding over `L / U` embeds `B(G)` onto the Galois-fixed points of `B(G_L)`,
with the apartment and metric comparisons of the statement. -/
theorem tameBuildingDescent : TameBuildingDescentStatement.{u} := by
  intro 𝔅 h𝔅 hUD F _ _ _ _ L _ _ _ _ _ _ _ hval e he htame G _ hG ρ hρ
  let : ValuativeExtension F L := ⟨hval⟩
  let U := tameDescentIntermediateField F L
  let : IsGalois F U := tameDescentIntermediateField_isGalois F L
  let Gᵤ := baseChanged F U G
  have hGᵤ : IsConnectedReductive Gᵤ := isConnectedReductive_baseChanged F U G hG
  have hval₁ : IsValuationExtension F U := ValuativeExtension.vle_iff_vle
  have hval₂ : IsValuationExtension U L := ValuativeExtension.vle_iff_vle
  have hindex₁ : IsRamificationIndex F U 1 := tameDescentIntermediateField_index F L
  have hindex₂ : IsRamificationIndex U L (Module.finrank U L) :=
    tameDescentIntermediateField_topIndex F L
  have hdegree : Module.finrank U L = e := tameDescentIntermediateField_degree F L he
  have hchar : ringChar 𝓀[U] = ringChar 𝓀[F] := tameDescentIntermediateField_residueChar F L
  have htame₂ : ¬ ringChar 𝓀[U] ∣ Module.finrank U L := by rwa [hchar, hdegree]
  obtain ⟨ρ₁, hρ₁⟩ := galoisBuildingAction.{u} 𝔅 h𝔅 F U hval₁ G hG
  obtain ⟨emb₁, h₁⟩ := unramifiedFiniteBuildingDescent.{u} 𝔅 h𝔅 hUD F U hval₁ hindex₁ G hG ρ₁ hρ₁
  obtain ⟨ρ₂, hρ₂⟩ := galoisBuildingAction.{u} 𝔅 h𝔅 U L hval₂ Gᵤ hGᵤ
  obtain ⟨emb₂, h₂⟩ := totallyRamifiedTameBuildingDescent.{u} 𝔅 h𝔅 hUD U L hval₂ hindex₂ htame₂ Gᵤ hGᵤ ρ₂ hρ₂
  let ρᵣ := 𝔅.relativeGaloisBuildingAction F U L G hG ρ
  have hρᵣ := 𝔅.isGaloisBuildingAction_relativeGaloisBuildingAction F U L G hG ρ hρ
  have hr := galoisBuildingActionUniqueness.{u} 𝔅 h𝔅 U L hval₂ Gᵤ hGᵤ ρ₂ ρᵣ hρ₂ hρᵣ
  rw [hr] at h₂
  let I := 𝔅.towerUpperMap F L U G hG emb₂
  let emb := I ∘ emb₁
  let c := 𝔅.towerBuildingComparison F U L G hG
  have hinj : Function.Injective emb := c.equiv.injective.comp (h₂.injective.comp h₁.injective)
  have hequiv (g : rationalPoints G) (x : 𝔅.building F G hG) :
      emb (g • x) = rationalExtend F L G g • emb x := by
    change I (emb₁ (g • x)) = rationalExtend F L G g • I (emb₁ x)
    rw [h₁.equivariant]
    change 𝔅.towerUpperMap F L U G hG emb₂ (rationalExtend F U G g • emb₁ x) = _
    rw [KPBuildingAssignment.towerUpperMap_smul h₂, ← towerBaseChangeIso_map_rationalExtend,
      towerBaseChangeIso_rationalExtend]
  have hrange : Set.range emb = {y | ∀ σ, ρ σ y = y} :=
    KPBuildingAssignment.range_towerDescentMap h𝔅 hρ hρ₁ h₁ h₂
  have ha := KPBuildingAssignment.HasTameApartmentComparison.tower (U := U) h₁.apartments h₂.apartments
  rw [Nat.mul_one, hdegree] at ha
  have hmetric := 𝔅.exists_galoisInvariantMetric h𝔅 ρ hρ
  exact ⟨emb, hinj, hequiv, hrange, ha,
    𝔅.hasTameMetricComparison_of_fixedPoints F L G hG ρ emb hinj hequiv hrange hmetric⟩

end Langlands.Geometry.Building
