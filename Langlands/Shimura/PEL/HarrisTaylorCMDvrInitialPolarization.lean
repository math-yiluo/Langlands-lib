import Langlands.Shimura.PEL.HarrisTaylorCMDvrPolarization
import Langlands.AbelianScheme.PolarizedFiniteLevel.QuasiSeparatedDualWitness
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalPolarizationLawsStatement
import Langlands.AbelianScheme.FieldAmpleExistenceProof
import Langlands.AbelianVariety.FiniteField.TateIsotropicQuotient

/-! # An initial polarization for a good model over a DVR -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

variable (P : Prerequisites.{0}) {S T : Scheme.{0}} (A : AbelianScheme S)

/-- An integral polarization together with the presentation of its target. -/
structure InitialPolarization where
  W : DualWitness A
  lam : A ⟶ W.dual P
  pol : W.IsPolarization P lam

namespace InitialPolarization

variable {P A} (J : InitialPolarization P A)

/-- Base change using the induced dual witness. -/
def pull (b : T ⟶ S) : InitialPolarization P ((baseChange b).obj A) where
  W := J.W.pullback P b
  lam := J.W.pullbackMap P b (J.W.pullback P b) J.lam
  pol := by
    let V := J.W.pullback P b
    exact P.polarizationBaseChange P.preservation P.square P.universality P.stability P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.compatibility S T b A
      J.W.hasDual J.W.geometry J.W.inverseBundle J.W.evaluation
      V.hasDual V.geometry V.inverseBundle V.evaluation J.lam J.pol

theorem rational : J.W.IsRationalPolarization P (homToHom0 J.lam) :=
  ⟨1, J.lam, one_pos, J.pol, by rw [Nat.cast_one, one_smul]⟩

variable (P) {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Choose an ample bundle on the generic fibre and extend twice its Mumford map. -/
def ofDvr (B : AbelianScheme (Spec (.of R))) : InitialPolarization P B := by
  let K := FractionRing R
  let W := DualWitness.ofQuasiSeparated B
  let j := Spec.algebraMap R K
  let G := (baseChange j).obj B
  let V := W.pullback P j
  have h := Langlands.GroupScheme.fieldAmpleExistence K G.toGrp G.smooth G.proper
    G.geometricallyConnected
  let L := h.choose
  let lam := lineBundleMumford P G V L
  have hp : V.IsPolarization P lam := lineBundleMumford_isPolarization_overField P V L h.choose_spec
  let f := extendDvrPolarizationDouble (V := R) K P B W lam hp
  exact ⟨W, f.val, f.property⟩

end InitialPolarization
end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
