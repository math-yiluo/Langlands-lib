import Langlands.Endoscopy.Classical.TitsUnitary
import Langlands.Endoscopy.GenericIntertwining.LeviChambers

/-! # A common compact subgroup for the split B, C and unitary intertwining operators -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Aubert.General
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.SplitBC.PadicPoints Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v

/-- In the p-adic split symplectic, odd special orthogonal and quasi-split unitary
models the integral subgroup is compact open, contains the indicated Tits lifts and
gives an Iwasawa decomposition for every conjugate of every standard parabolic. -/
def ClassicalWeylCompactStatement : Prop :=
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) (n : ℕ),
    let K := SplitBC.integralModel F b n
    IsCompact (K : Set (SplitBC.points b n F.Carrier)) ∧
    IsOpen (K : Set (SplitBC.points b n F.Carrier)) ∧
    (∀ (w : Signed n) (g : SplitBC.points b n F.Carrier),
      (BC.frame F b n).read g = ClassicalTits.matrix (BC.kind b) F.Carrier w → g ∈ K) ∧
    ∀ M, ∀ Q ∈ parabolicsWithLevi (fun c => SplitBC.standardParabolic (b := b) F c) M,
      ∀ g : SplitBC.points b n F.Carrier, ∃ q ∈ Q.P, ∃ k ∈ K, g = q * k) ∧
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : SplitBC.Family) (n : ℕ),
    let K := QuasiSplitUnitary.integralModel F E b n
    IsCompact (K : Set (QuasiSplitUnitary.points F E b n)) ∧
    IsOpen (K : Set (QuasiSplitUnitary.points F E b n)) ∧
    (∀ (w : Signed (SplitBC.size b n)), w.valid .linear → ∀ g : QuasiSplitUnitary.points F E b n,
      (Unitary.frame F E b n).read g = ClassicalTits.matrix .linear E.Carrier w → g ∈ K) ∧
    ∀ M, ∀ Q ∈ parabolicsWithLevi (fun c => QuasiSplitUnitary.standardParabolic F E b c) M,
      ∀ g : QuasiSplitUnitary.points F E b n, ∃ q ∈ Q.P, ∃ k ∈ K, g = q * k)

end Langlands.Endoscopy.GenericIntertwining
