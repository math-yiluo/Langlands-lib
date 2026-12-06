import Langlands.BaseChange.PadicSubfieldNormalization
import Langlands.BushnellKutzko.MinimalElementInvariants
import Langlands.Weil.Local.ExtensionResidue

/-! # Residue degrees of the integral closure and the p-adic embedding -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko IsLocalRing ValuativeRel Weil.Local

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (L : PadicField.{v} p)
  [Algebra F.Carrier L.Carrier] [IsScalarTower (Padic p) F.Carrier L.Carrier]
  [FiniteDimensional F.Carrier L.Carrier]

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
private local instance : ValuativeRel L.Carrier := L.canonicalTopologicalData.valuativeRel

/-- In a finite p-adic extension, the residue degree defined by length is the
residue degree of the associated embedding over `ℚ_[p]`. -/
def PadicSubfieldResidueDegreeStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (L : PadicField.{v} p)
    [Algebra F.Carrier L.Carrier] [IsScalarTower (Padic p) F.Carrier L.Carrier]
    [FiniteDimensional F.Carrier L.Carrier],
    subfieldResidueDegree F.Carrier L.Carrier =
      extensionResidueDegree F L (IsScalarTower.toAlgHom (Padic p) F.Carrier L.Carrier)

/-- Proof of `PadicSubfieldResidueDegreeStatement`. -/
theorem padicSubfieldResidueDegree : PadicSubfieldResidueDegreeStatement.{u, v} := by
  intro p _ F L _ _ _
  let R := subfieldIntegers F.Carrier L.Carrier
  let : IsDiscreteValuationRing R := subfieldIntegers_isDiscreteValuationRing F.Carrier L.Carrier
  let : Algebra.IsIntegral 𝒪[F.Carrier] R := inferInstanceAs
    (Algebra.IsIntegral 𝒪[F.Carrier] (integralClosure 𝒪[F.Carrier] L.Carrier))
  have hinj : Function.Injective (algebraMap 𝒪[F.Carrier] R) := by
    intro x y h
    apply Subtype.ext
    exact (algebraMap F.Carrier L.Carrier).injective (congrArg Subtype.val h)
  let : IsLocalHom (algebraMap 𝒪[F.Carrier] R) :=
    (show (algebraMap 𝒪[F.Carrier] R).IsIntegral from Algebra.IsIntegral.isIntegral).isLocalHom hinj
  let TF := F.canonicalTopologicalData
  let TL := L.canonicalTopologicalData
  let ι := IsScalarTower.toAlgHom (Padic p) F.Carrier L.Carrier
  let k := ResidueField R
  let η : k ≃+* TL.ResidueField := ResidueField.mapEquiv (padicSubfieldIntegerEquiv F L)
  let : Finite TF.ResidueField := TF.finite_residueField
  let : Finite TL.ResidueField := TL.finite_residueField
  let : Finite k := Finite.of_equiv TL.ResidueField η.symm.toEquiv
  have hcard : Nat.card k =
      TF.residueCardinality ^ Module.finrank TF.ResidueField k :=
    Module.natCard_eq_pow_finrank (K := TF.ResidueField) (V := k)
  rw [← subfieldResidueDegree_eq_finrank L.Carrier] at hcard
  have h := (Nat.card_congr η.toEquiv).symm.trans hcard
  exact (Nat.pow_right_injective TF.residueCardinality_gt_one)
    (h.symm.trans (extensionResidueCardinality F L ι))

end Langlands.BaseChange
