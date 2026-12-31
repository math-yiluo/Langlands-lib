import Langlands.Endoscopy.Tempered.CriticalSatakeStatement
import Langlands.Stabilization.Global.HeckeEulerBlocks
import Langlands.Global.Factors.CuspidalSplitCentreUnitaryStatement

/-! # Unitary cuspidal labels for the critical comparison -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2300000
open Filter
open scoped Classical
open Langlands.Global Langlands.Automorphic Langlands.Unramified
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.Global

universe B

/-- One unitary central character realization and one spectral presentation per
label. Exhaustiveness is required only in ranks dividing the standard degree. -/
structure UnitaryLabels
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    [CompactSpace (AdeleQuotient K)] {C : CuspidalData.{B}} {N : ℕ} {X : HeckeStage F}
    (Φ : HeckeParameter X K C N) where
  rep : ∀ a : Σ m, C.Class m, CuspidalOperatorRealization K (a.1.val - 1)
  unitary : ∀ a, HasUnitaryCentralCharacter (rep a)
  distinct : Function.Injective (fun a => PositiveRankCuspidalClass.ofFixedRank (rep a).isoClass)
  complete : ∀ (d : ℕ), d + 1 ∣ N → ∀ S : CuspidalOperatorRealization K d,
    HasUnitaryCentralCharacter S →
    ∃ l : C.Class d.succPNat, (rep ⟨d.succPNat, l⟩).isoClass = S.isoClass
  pres : ∀ a, CuspidalSpectralPresentation.{0,0} (rep a)
  polynomial : ∀ a, ∀ᶠ w in cofinite, ∀ hw : w ∉ (pres a).exceptional,
    a.2 ∈ Φ.unramified w a.1 ∧
    Matrix.charpoly (lWeil (Φ.finite w a.1 a.2).val frobenius).val =
      satakeProduct 1 ((pres a).spectralSystem.eigenvalues w hw)

/-- Handle the normalization of the main action and all rational real
shifts of the cuspidal classes using the same unshifted data. -/
def CriticalUnitaryLabelsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    [CompactSpace (AdeleQuotient K)] {C : CuspidalData.{B}} {N : ℕ} {X : HeckeStage F}
    {Φ : HeckeParameter X K C N}, UnitaryLabels Φ →
    (∀ χ : HeckeCharacter K, (∀ x, ‖(χ x : ℂ)‖ = 1) →
      CuspidalPolynomials Φ χ.finiteUniformizerValue) ∧
    Nonempty (HeckeEulerBlocks.Twists.{B,0} Φ) ∧
    (Langlands.Automorphic.Unramified.CuspidalEulerConstituentRecoveryAt.{0,0} K → Φ.Rigid)

end Langlands.Endoscopy.Tempered
