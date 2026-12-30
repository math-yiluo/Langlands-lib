import Langlands.Endoscopy.Classical.TitsEvenFullTopology
import Langlands.Endoscopy.GenericIntertwining.LeviChambers

/-! # A common compact subgroup for the two even orthogonal groups -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalTits.Even
open EvenOrthogonal.MatrixModel (points standardParabolic)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
  Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v

/-- One compact open subgroup of the ambient general linear group contains all
rational Tits representatives and restricts to compact open subgroups giving the
Iwasawa decompositions for both even orthogonal groups, for every parabolic. -/
def OrthogonalWeylCompactStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ),
    ∃ H : Subgroup (GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier),
      IsCompact (H : Set (GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)) ∧
      IsOpen (H : Set (GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier)) ∧
      (∀ (L : Type v) [Field L] [CharZero L] [Algebra F.Carrier L] (ρ : L)
          (hρ : ρ ^ 2 = algebraMap F.Carrier L d) (w : Signed (m + 1))
          (g : GeneralLinear (SplitBC.size .sp (m + 1)) F.Carrier),
        ((splitting m d ρ hρ)⁻¹).val * g.val.map (algebraMap F.Carrier L) *
          (splitting m d ρ hρ).val = ClassicalTits.matrix .even L w → g ∈ H) ∧
      (let K := H.comap (points m d).subtype
       IsCompact (K : Set (points m d)) ∧ IsOpen (K : Set (points m d)) ∧
       ∀ M, ∀ Q ∈ parabolicsWithLevi (fun s => standardParabolic F s) M,
         ∀ g : points m d, ∃ q ∈ Q.P, ∃ k ∈ K, g = q * k) ∧
      (let K := H.comap (fullPoints m d).subtype
       IsCompact (K : Set (fullPoints m d)) ∧ IsOpen (K : Set (fullPoints m d)) ∧
       ∀ (hf : FullParabolicStatement.{u}) M,
         ∀ Q ∈ parabolicsWithLevi (fun s => fullParabolic hf F s) M,
           ∀ g : fullPoints m d, ∃ q ∈ Q.P, ∃ k ∈ K, g = q * k)

end Langlands.Endoscopy.GenericIntertwining
