import Langlands.Endoscopy.Tempered.CriticalUnitaryLabelsStatement
import Langlands.Stabilization.Global.HeckeBlockTransfer

/-! # Lower-degree twists from the chosen cuspidal classes -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Filter
open scoped Classical
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.Global HeckeSpectrum HeckeBlockTransfer

universe B

/-- Localize the relabeling by an actual determinant twist. Both exchanges
and representatives of lower classes use only the given dual charts. -/
def CriticalLowerTwistStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    [CompactSpace (AdeleQuotient K)] {C : CuspidalData.{B}} {N : ℕ} {X : HeckeStage F}
    {P : HeckeParameter X K C N},
    (∀ᶠ v in cofinite, ∀ hv : v ∉ X.U.bad, Nonempty (HeckeDualBlocks.Chart P hv)) →
    Nonempty (Exchange P) ∧
    (∀ c : X.U.CA X.D, ∃ p, Represents P c p) ∧
    ∀ {R : HeckeRanks F K C} (L : HeckeLower R N)
      (A : UnitaryLabels P) (D : UnitaryLabels L.G.P) (χ : HeckeCharacter K),
      (∀ m (π : C.Class m), (A.rep ⟨m, L.τ.map m π⟩).isoClass =
        ((D.rep ⟨m, π⟩).heckeDeterminantTwist χ).isoClass) →
      (∀ p, Represents L.G.P L.c p → ∃ T : Twist P L, T.input = p ∧
        ∀ v w, T.z v w = χ.finiteUniformizerValue w.val) ∧
      ((∀ᶠ v in cofinite, ∀ hv : v ∉ L.G.Z.U.bad, Nonempty (HeckeDualBlocks.Chart L.G.P hv)) →
        ∃ T : Twist P L, ∀ v w, T.z v w = χ.finiteUniformizerValue w.val)

end Langlands.Endoscopy.Tempered
