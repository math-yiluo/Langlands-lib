import Langlands.Geometry.Building.TorusFiltration.InducedPowerTransfer
import Langlands.Geometry.Building.TorusFiltration.TameDegree
import Langlands.Geometry.Building.KPLocalTorusCharacterFiltration
import Mathlib.FieldTheory.Normal.Closure

/-! # A prime-to-residue-characteristic factorization for a weakly induced torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4000

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F
local notation "Ω" => SeparableClosure F

variable (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))

/-- A degree power on the original torus factors through an induced
torus, with degree prime to the residue characteristic. -/
structure WeaklyInducedFactorization where
  induced : CommGroupScheme (Spec (CommRingCat.of K))
  isInduced : IsInducedTorus induced
  inclusion : T ⟶ induced
  transfer : induced ⟶ T
  degree : ℕ
  coprime : degree.Coprime (ringChar (IsLocalRing.ResidueField O))
  composite : inclusion ≫ transfer = (degree : ℤ) • 𝟙 T

/-- A weakly induced torus admits a prime-to-residue-characteristic power
factorization through an induced torus. -/
theorem nonemptyWeaklyInducedFactorization (hT : IsTorus T.toGrp)
    (hWeak : IsWeaklyInducedTorus F T) : Nonempty (WeaklyInducedFactorization F T) := by
  obtain ⟨L, hL, hTame, hInd⟩ := hWeak
  let : FiniteDimensional K L := hL
  let : Algebra.IsSeparable K L := Algebra.isSeparable_tower_bot_of_isSeparable K L Ω
  let L' := IntermediateField.normalClosure K L Ω
  let S := localTorusSplittingData F T hT
  let E : IntermediateField K Ω := L' ⊔ S.L
  let : FiniteDimensional K E := inferInstanceAs (FiniteDimensional K ↥(L' ⊔ S.L))
  let : IsGalois K E := ⟨⟩
  have hLE : L ≤ E := (IntermediateField.le_normalClosure L).trans le_sup_left
  have hSE : S.L ≤ E := le_sup_right
  let algL : Algebra L E := (IntermediateField.inclusion hLE).toAlgebra
  let : Algebra L E := algL
  let : SMul L E := algL.toSMul
  let algS : Algebra S.L E := (IntermediateField.inclusion hSE).toAlgebra
  let : Algebra S.L E := algS
  let : SMul S.L E := algS.toSMul
  let : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq (R := K) (S := L) (A := E)
    fun _ => rfl
  let : IsScalarTower K S.L E := IsScalarTower.of_algebraMap_eq (R := K) (S := S.L) (A := E)
    fun _ => rfl
  have hSplit := S.splits.baseChange_fieldTower K S.L E T.toGrp
  obtain ⟨U, i, j, hU, hij⟩ :=
    InducedPowerTransfer.exists_degree_power_factorization K L E T hInd hSplit
  let κ := IsLocalRing.ResidueField O
  let : Algebra 𝓀[F] κ := (residueToFixedField F).toAlgebra
  have hm : (Module.finrank K L).Coprime (ringChar κ) := by
    rw [← Algebra.ringChar_eq 𝓀[F] κ, Nat.coprime_comm,
      (CharP.prime_ringChar 𝓀[F]).coprime_iff_not_dvd]
    exact not_dvd_finrank_of_tame F L hTame
  exact ⟨⟨U, hU, i, j, Module.finrank K L, hm, hij⟩⟩

end Langlands.Geometry.Building
