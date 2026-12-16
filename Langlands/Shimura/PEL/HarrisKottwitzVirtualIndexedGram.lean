import Langlands.Shimura.PEL.HarrisKottwitzVirtualBettiOrderProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMIndexStatement
import Langlands.Shimura.PEL.HarrisKottwitzVirtualReturnedGram

/-! # Integral Gram orders for the joint quadratic basis -/
noncomputable section
open Module IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.PrimeLocalIntegers Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
open CrystalPeriod KottwitzDual

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "F" => FractionRing (WittVector p k)
private local instance : CharZero F := charZero_of_injective_ringHom
  (DieudonneModule.padicToWittFraction p k).injective

/-- Nonvanishing and order comparison of the rational Gram determinant and
the operator determinant, with even half-difference in the nonsplit case. -/
def IndexedGram (split : Prop) (g : ℚ) (o : F) : Prop :=
  g ≠ 0 ∧ o ≠ 0 ∧ ∃ t : ℤ, wittOrder p k (algebraMap ℚ F g) =
    wittOrder p k o + 2 * t ∧ (¬ split → Even t)

namespace WittQuadratic
variable {p k} {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {M : Type} [Field M] [NumberField M] [IsCMField M] [Algebra L M]
    {τ : L →+* ℂ} {θ : ℂ ≃+* PadicAlgCl p} {C : WittClosure p k} {r : ℕ} {g : M}
    (Q : WittQuadratic C θ.toRingHom τ) (T : VirtualCMModel θ r g)
    [Algebra (ResidueField T.trait.R) k] (P : Prerequisites.{0})
    (u : ComplexExponentialSystem) (H : CMTraceBasis M)
    (d : VirtualDieudonne.FiniteSource p k) (cD : d.D.CoherentDual)
    (f : u.RegularPeriodFrame T.complexAction)
    (Ω : ComplexRiemannForm (u.obj T.complexFibre).periodLattice)
    {I : Type} [Fintype I] [DecidableEq I] (b : Basis I L M)
local notation "Δd" => d.withDual cD
local notation "BT" => T.geometric k
local notation "N" => (Δd).realization.obj ((BT).pDivisibleGroup p)

/-- The same basis of the regular field can be used for both the integral index
and the parity of the Betti change of basis. -/
theorem indexedGram (hidx : T.PeriodIndex k P u H d cD f Ω)
    (v : Basis (I ⊕ I) W (N).X) :
    let J := T.geometricPolarization k P
    let μ := J.W.cmAverage P (T.geometricAction k) (homToHom0 J.lam) H
    let op := VirtualDatum.frameOperator (P := P) (B := BT) (Y := J.W) (Δ := Δd)
      (VirtualDatum.weilTowerIso P J.W (Δd)) μ
    IndexedGram p k (frobeniusPerm L p θ.toRingHom τ = τ)
      (periodDet (jointFieldBasis b Q) (u.normalizedRegularForm T.complexAction f Ω) H)
      (operatorMatrix (v.baseChange F) op).det := by
  let := u.periodModule T.complexAction
  let := u.periodModule_isScalarTower T.complexAction
  let e := Module.finBasis ℤ (u.obj T.complexFibre).periodLattice
  let w := e.reindex ((e.baseChange ℚ).indexEquiv ((jointFieldBasis b Q).map (f.restrictScalars ℚ)))
  have hv := hidx (I ⊕ I) (jointFieldBasis b Q) v w
  exact ⟨hv.1, hv.2.1, _, hv.2.2, fun h => (Q.bettiOrder T u f b w h).2⟩

end WittQuadratic
end Langlands.Shimura.PEL.KottwitzPointCount
