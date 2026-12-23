import Langlands.Endoscopy.Classification.BinaryPairing
import Langlands.Endoscopy.Classification.BinaryParameter
import Langlands.Endoscopy.Classification.BinaryTransfer
import Langlands.Endoscopy.Classification.GeneralStep

/-! # Doubled weights on the split binary packet table -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Correspondence Langlands.Weil.Local Langlands.Hecke HarmonicAnalysis
open Langlands.Aubert.Twisted Packet LocalGroup BinaryPairing

universe u v w i g r o a
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

def BinaryCoordinate.weight {H : LocalGroup.{g}} (R : BinaryCoordinate F H)
    (χ : QuasiCharacter F) : H.identity.toSubgroup →* ℂˣ :=
  let _ := F.canonicalTopologicalData.topology
  χ.toMonoidHom.comp (R.chart.trans R.identify).symm.toMonoidHom

/-- A normalized test supported on a translate of a compact open subgroup. -/
def LocalGroup.translateTest (H : LocalGroup.{g}) (g : H.X) (K : OpenSubgroup H.X)
    (hk : IsCompact (K : Set H.X)) : SchwartzBruhat H.X :=
  TestFunction.leftTranslate g (HeckeAlgebra.normalizedIndicator H.haar K hk)

/-- Principal transfer and the determinant action at a doubled split weight
recover the packet size, both indexing properties, the signed decomposition
and unitarity. The second relation reads the normalization from a matching
pair for the reflection test. -/
def BinaryTableStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (e : ReciprocityCandidate F)
    (ψ : (binaryIndex F).Param) (χ : QuasiCharacter F), BinaryWeight F e ψ χ → χ = χ⁻¹ →
    ∀ L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F),
    let B := L.table none
    let x := (binaryIndex F).key ψ
    let H := B.group x
    let T := L.transfer none
    DoubleBlock (B.P x).family → B.EvenAction x → T.ECR1 x → L.BinaryTransfer F e ψ →
    ∀ D : IndexTwo H.identity.toSubgroup, (∀ t, D.conjugation t = t⁻¹) →
      Fintype.card (B.packet x).Occ = 2 ∧ (B.packet x).MultiplicityFree ∧
      B.PairingBijection x ∧ B.UnitaryMembers x ∧
      ∃ (R : BinaryCoordinate F H) (k : Bool),
        let μ := R.weight F χ
        Signed (B.P x).family H D μ (B.packet x) k ∧
        ∃ J : OpenSubgroup H.X, J ≤ H.identity ∧
          ∀ (K : OpenSubgroup H.X) (hk : IsCompact (K : Set H.X)), K ≤ J →
            ∀ c : (B.P x).I,
              let E := T.E x (Packet.e c)
              let f := H.translateTest D.ε K hk
              B.S.Support (B.P x) (Packet.e c) f ∧
                B.S.distribution (B.P x) (B.packet x) (Packet.e c) f = reflectionSign k ∧
                (T.ECR2 x → ∀ h, E.Matches f h → E.value h = reflectionSign k)

end Langlands.Endoscopy.Classification
