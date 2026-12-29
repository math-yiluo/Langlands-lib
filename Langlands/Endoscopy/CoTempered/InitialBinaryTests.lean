import Langlands.Endoscopy.CoTempered.TableSpectrum
import Langlands.Endoscopy.Classification.BinaryTransfer

/-! # Reading the doubled weight from principal transfer on a fixed torus -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe t v k i g r o a

/-- Cofinal matching tests in the coordinates of the inducing character.
The component index converts the connected value to the packet trace. -/
def InitialBinaryTests.Matching {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
    (J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B) (y : TableOcc B)
    (χ : (B.group y.key).identity.toSubgroup →* ℂˣ) : Prop :=
  let H := B.group y.key
  let T := J.L y.key
  ∀ U : OpenSubgroup H.X, ∃ (R : OpenSubgroup H.X) (hR : IsCompact (R : Set H.X))
    (hle : R ≤ H.identity), R ≤ U ∧ ∀ z : H.identity.toSubgroup,
      ∃ f, T.matching T.principal f (H.torusTest R hR hle z) ∧
        ((B.C.kind (B.P y.key).group).index : ℂ) * T.extendedTheta f = 2 * (χ z : ℂ)

/-- The same character occurs in the restriction of every packet member. -/
def InitialBinaryTestsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} (J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B)
    (y : TableOcc B), B.Presents y.key → J.ECR1 y.key →
    let H := B.group y.key
    H.AbelianIndexTwo → ∀ χ : H.identity.toSubgroup →* ℂˣ,
      InitialBinaryTests.Matching J y χ → IsOpen (χ.ker : Set H.identity.toSubgroup) ∧
        ∀ j, H.ContainsLine ((B.packet y.key).label j) χ

end Langlands.Endoscopy.CoTempered
