import Langlands.BaseChange.CyclicInductionCharacter
import Langlands.BaseChange.HoweFactorizationCompositumArithmetic
import Langlands.BaseChange.PadicUnramifiedNormFactors

/-! # The norm character in a Howe factorization -/

noncomputable section

namespace Langlands.BaseChange

open IntermediateField LocalClassField Weil.Local

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional (Padic p) L := FiniteDimensional.trans (Padic p) F.Carrier L

private abbrev intermediatePadicField (L : IntermediateField F.Carrier K.Carrier) :
    PadicField p where
  Carrier := L

private local instance (E D : IntermediateField F.Carrier K.Carrier) : Algebra D ↥(E ⊔ D) :=
  (inclusion le_sup_right).toAlgebra

private local instance (E D : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower (Padic p) D ↥(E ⊔ D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional D ↥(E ⊔ D) :=
  FiniteDimensional.right (Padic p) D ↥(E ⊔ D)

/-- Pulling the character for `E/F` back along the norm of the scale field `D/F`
gives a character with kernel the norm subgroup for `ED/D`. -/
def HoweFactorizationNormCharacterStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier] (E D : IntermediateField F.Carrier K.Carrier)
    [IsGalois F.Carrier E] (κ : F.Carrierˣ →* Circle),
    F.canonicalTopologicalData.ramificationIndex =
      (intermediatePadicField F K E).canonicalTopologicalData.ramificationIndex →
    κ.ker = normSubgroup F.Carrier E →
    (κ.comp (normUnits F.Carrier D)).ker = normSubgroup D ↥(E ⊔ D)

/-- Proof of `HoweFactorizationNormCharacterStatement`. -/
theorem howeFactorizationNormCharacter : HoweFactorizationNormCharacterStatement.{u, v} := by
  intro p _ F K _ _ _ E D _ κ he hκ
  let PE := intermediatePadicField F K E
  let PD := intermediatePadicField F K D
  let PM := intermediatePadicField F K (E ⊔ D)
  let TF := F.canonicalTopologicalData
  let TD := PD.canonicalTopologicalData
  let TM := PM.canonicalTopologicalData
  let eD := IsScalarTower.toAlgHom (Padic p) F.Carrier D
  let f := extensionResidueDegree F PD eD
  have hdegree : Module.finrank D ↥(E ⊔ D) =
      Module.finrank F.Carrier E / Nat.gcd (Module.finrank F.Carrier E) f :=
    (howeFactorizationCompositumArithmetic p F K E D he).1
  have hpow : orderOf ((κ TF.uniformizerUnit) ^ f) = Module.finrank D ↥(E ⊔ D) := by
    rw [orderOf_pow' _ (extensionResidueDegree_pos F PD eD).ne',
      orderOf_kappa_uniformizer F PE κ he hκ, hdegree]
  have hf : letI := TF.valuativeRel; letI := TD.valuativeRel; IsResidueDegree F.Carrier D f :=
    extensionResidueCardinality F PD eD
  have hED : TD.ramificationIndex = TM.ramificationIndex :=
    howeCompositum_ramificationIndex_eq F K E D he
  ext x
  rw [MonoidHom.mem_ker]
  change κ (normUnits F.Carrier D x) = 1 ↔ x ∈ normSubgroup D ↥(E ⊔ D)
  have hx : TF.ord (normUnits F.Carrier D x : F.Carrier) = (f : ℤ) * TD.ord (x : D) :=
    ord_localNorm_eq_residueDegree_mul TF TD hf x
  rw [kappa_eq_uniformizer_zpow F PE κ he hκ, hx, zpow_mul, zpow_natCast,
    ← orderOf_dvd_iff_zpow_eq_one, hpow]
  exact (unramifiedNormMembership p PD PM TD TM hED x).symm

end Langlands.BaseChange
