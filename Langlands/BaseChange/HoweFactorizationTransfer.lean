import Langlands.BaseChange.HoweFactorizationTransferMagnitude
import Langlands.BaseChange.HoweFactorizationTransferSign
import Langlands.LocalField.PadicTowerModuleTopology

/-! # The cyclic-induction transfer factor under Howe factorization -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko IntermediateField JacquetLanglands ValuativeRel
open scoped IntermediateField

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional (Padic p) L := FiniteDimensional.trans (Padic p) F.Carrier L

private abbrev intermediatePadicField (L : IntermediateField F.Carrier K.Carrier) :
    PadicField p where
  Carrier := L

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
private local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier

private local instance (L : IntermediateField F.Carrier K.Carrier) : TopologicalSpace L :=
  (intermediatePadicField F K L).canonicalTopologicalData.topology
private local instance (L : IntermediateField F.Carrier K.Carrier) : ValuativeRel L :=
  (intermediatePadicField F K L).canonicalTopologicalData.valuativeRel
private local instance (L : IntermediateField F.Carrier K.Carrier) : IsNonarchimedeanLocalField L :=
  (intermediatePadicField F K L).canonicalTopologicalData.localField

private local instance (E D : IntermediateField F.Carrier K.Carrier) : Algebra D ↥(E ⊔ D) :=
  (inclusion le_sup_right).toAlgebra

private local instance (E D : IntermediateField F.Carrier K.Carrier) : IsScalarTower (Padic p) D ↥(E ⊔ D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField F.Carrier K.Carrier) : IsScalarTower F.Carrier D ↥(E ⊔ D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField F.Carrier K.Carrier) : FiniteDimensional D ↥(E ⊔ D) :=
  FiniteDimensional.right (Padic p) D ↥(E ⊔ D)

private theorem inductionTransferFactorOne_spectral_eq_canonical
    (E D : IntermediateField F.Carrier K.Carrier) {r m : ℕ}
    (b : Module.Basis (Fin r) D ↥(E ⊔ D)) (g : GeneralLinear m ↥(E ⊔ D)) :
    let canonicalFactor := inductionTransferFactorOne b g
    letI := LocalField.FiniteExtension.valuativeRel F.Carrier D
    letI spectralNorm := LocalField.FiniteExtension.normedField F.Carrier D
    letI : TopologicalSpace D := spectralNorm.toNormedField.toUniformSpace.toTopologicalSpace
    letI := LocalField.FiniteExtension.isLocalField F.Carrier D
    inductionTransferFactorOne b g = canonicalFactor := by
  have hcanonical (x : D) :
      LocalField.residueNormalizedAbsoluteValue F.Carrier (Algebra.norm F.Carrier x) =
        LocalField.residueNormalizedAbsoluteValue D x := by
    let : IsModuleTopology F.Carrier D :=
      PadicField.padicTowerModuleTopology p F (intermediatePadicField F K D)
    exact TwistedLocalDescent.residueNormalizedAbsoluteValue_norm x
  let := LocalField.FiniteExtension.valuativeRel F.Carrier D
  let spectralNorm := LocalField.FiniteExtension.normedField F.Carrier D
  let : TopologicalSpace D := spectralNorm.toNormedField.toUniformSpace.toTopologicalSpace
  let := LocalField.FiniteExtension.isLocalField F.Carrier D
  let := LocalGalois.localNormedField F.Carrier
  let := LocalGalois.localNormedField_complete F.Carrier
  let := LocalGalois.localNormedField_ultrametric F.Carrier
  let := LocalField.FiniteExtension.normedAlgebra F.Carrier D
  let : IsModuleTopology F.Carrier D := isModuleTopologyOfFiniteDimensional
  have hspectral (x : D) :=
    TwistedLocalDescent.residueNormalizedAbsoluteValue_norm (F := F.Carrier) (E := D) x
  simp only [inductionTransferFactorOne, ← hspectral, ← hcanonical]

/-- In a tame Howe factorization `γ = δa`, the Henniart–Herb transfer factor changes by
`(-1)^((r-1)m ord_D(δ))`, with the cyclic generators and unit eigenvectors chosen in
each tower. -/
def HoweFactorizationTransferStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier]
    (E : IntermediateField F.Carrier K.Carrier) (γ δ : K.Carrierˣ)
    (y : (subfieldIntegers F.Carrier K.Carrier)ˣ) (N : ℕ) (c : F.Carrier),
    F.canonicalTopologicalData.ramificationIndex =
      (intermediatePadicField F K E).canonicalTopologicalData.ramificationIndex →
    (y : subfieldIntegers F.Carrier K.Carrier) - 1 ∈ subfieldMaximalIdeal F.Carrier K.Carrier →
    (γ : K.Carrier) = (δ : K.Carrier) * ((y : subfieldIntegers F.Carrier K.Carrier) : K.Carrier) →
    F.Carrier⟮(γ : K.Carrier)⟯ = ⊤ → IsUnit (N : 𝒪[F.Carrier]) →
    (δ : K.Carrier) ^ N = algebraMap F.Carrier K.Carrier c →
    let D := F.Carrier⟮(δ : K.Carrier)⟯
    let M := E ⊔ D
    let a := Units.map (subfieldIntegers F.Carrier K.Carrier).val.toMonoidHom y
    let d := (intermediatePadicField F K D).canonicalTopologicalData.ord
      (⟨(δ : K.Carrier), mem_adjoin_simple_self F.Carrier (δ : K.Carrier)⟩ : D)
    ∀ (r m r' m' : ℕ) (b : Module.Basis (Fin r) F.Carrier E)
      (k : Module.Basis (Fin m) E K.Carrier)
      (b' : Module.Basis (Fin r') D M) (k' : Module.Basis (Fin m') M K.Carrier)
      (σ : Gal(E/F.Carrier)) (τ : Gal(M/D)),
    IsCyclicAlgebra σ r → IsCyclicAlgebra τ r' →
    ∀ (κ : F.Carrierˣ →* Circle) (κ' : Dˣ →* Circle),
    κ.ker = LocalClassField.normSubgroup F.Carrier E →
    κ'.ker = LocalClassField.normSubgroup D M →
    ∀ (e : E) (e' : M),
    LocalField.residueNormalizedAbsoluteValue E e = 1 →
    LocalField.residueNormalizedAbsoluteValue M e' = 1 →
    σ e = (-1) ^ (m * (r - 1)) * e →
    τ e' = (-1) ^ (m' * (r' - 1)) * e' →
    IsRegularSemisimple (restrictionEmbedding b m (multiplicationMatrix k γ)) →
    IsRegularSemisimple (restrictionEmbedding b' m' (multiplicationMatrix k' a)) →
    inductionTransferFactor b κ σ e (multiplicationMatrix k γ) =
      (-1 : ℂ) ^ (((r : ℤ) - 1) * (m : ℤ) * d) *
        inductionTransferFactor b' κ' τ e' (multiplicationMatrix k' a)

set_option maxHeartbeats 1500000 in
/-- Proof of `HoweFactorizationTransferStatement`. -/
theorem howeFactorizationTransfer : HoweFactorizationTransferStatement.{u, v} := by
  intro p _ F K _ _ _ E γ δ y N c he hy hγ hgen hN hδ D M a d r m r' m' b k b' k' σ τ
    hσ hτ κ κ' hκ hκ' e e' heunit he'unit heeig he'eig hreg hreg'
  have hmag := howeFactorizationTransferMagnitude F.Carrier K.Carrier E γ δ y N c
    hy hγ hgen hN hδ r m r' m' b k b' k'
  have hpositive := hmag.trans
    (inductionTransferFactorOne_spectral_eq_canonical F K E D b' (multiplicationMatrix k' a))
  have hsign : inductionTransferFactorTwo κ σ r e (multiplicationMatrix k γ) =
      (-1 : ℂ) ^ (((r : ℤ) - 1) * (m : ℤ) * d) *
        inductionTransferFactorTwo κ' τ r' e' (multiplicationMatrix k' a) :=
    howeFactorizationTransferSign p F K E γ δ y N c he hy hγ hgen hN hδ
      r m r' m' b k b' k' σ τ hσ hτ κ κ' hκ hκ' e e' heunit he'unit heeig he'eig hreg hreg'
  rw [inductionTransferFactor, inductionTransferFactor, hpositive, hsign]
  ac_rfl

end Langlands.BaseChange
