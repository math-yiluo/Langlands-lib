import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.AdicEulerPoincareReduction
import Langlands.Correspondence.Laumon.LocalTermsProof
import Langlands.Correspondence.Laumon.ZeroExtensionLocalTermsProof
import Langlands.Correspondence.Laumon.CurveLocalizationEulerCharacteristicProof
import Langlands.Correspondence.Laumon.TorsionEulerPoincareProof
import Langlands.Correspondence.Laumon.LisseTorsionModelReduction
import Langlands.Correspondence.Laumon.LisseLatticeReductionProof
import Langlands.Correspondence.Laumon.LatticeReductionRank
import Langlands.Correspondence.Laumon.LatticeReductionSwanProof
import Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicReduction
import Langlands.Correspondence.Laumon.LatticeReductionModelReduction
import Langlands.Correspondence.Laumon.FiniteLocallyConstantGenericIsoProof
import Langlands.Correspondence.Laumon.MonodromyLatticeEulerCharacteristic

/-!
# The Grothendieck–Ogg–Shafarevich formula for `ℓ`-adic sheaves and complexes

This module proves `AdicEulerPoincareStatement` (module
`Langlands.Correspondence.Laumon.EulerPoincare`), Laumon's Théorème (2.2.1.2) (Laumon 1987,
p. 156): on a proper smooth integral curve `X` over a finite field `k`, with `ℓ ≠ char k`, the
compact-support Euler characteristic formula for a lisse `ℓ`-adic sheaf on a nonempty open `U`,
and the Euler characteristic formula for a bounded constructible complex on `X`.

The theorem `adicEulerPoincareReduction` derives the statement from five inputs; each is a
theorem of the Library:

* the formula with finite coefficients `TorsionEulerPoincareStatement` is
  `torsionEulerPoincare`;
* the local terms `LocalTermsStatement` is `localTermsStatement`;
* the local terms of an extension by zero `ZeroExtensionLocalTermsStatement` is
  `zeroExtensionLocalTerms`;
* the finite coefficient model `LisseTorsionModelStatement` is `lisseTorsionModelReduction`
  applied to the existence of lattice reductions `lisseLatticeReduction` and to the comparisons
  of rank `latticeReductionRank`, of Swan conductors `latticeReductionSwan`, and of
  compact-support Euler characteristics, which `latticeReductionEulerCharacteristicReduction`
  obtains from `finiteLocallyConstantGenericIso` and from `latticeReductionModelReduction`
  applied to `monodromyLatticeEulerCharacteristic`;
* the localization formula `CurveLocalizationEulerCharacteristicStatement` is
  `curveLocalizationEulerCharacteristic`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The Grothendieck–Ogg–Shafarevich formula for `ℓ`-adic sheaves and complexes** (Laumon 1987,
Théorème (2.2.1.2)). `adicEulerPoincareReduction` applied to `torsionEulerPoincare`,
`localTermsStatement`, `zeroExtensionLocalTerms`, the finite coefficient model obtained from
`lisseTorsionModelReduction`, and `curveLocalizationEulerCharacteristic`. -/
theorem adicEulerPoincare : AdicEulerPoincareStatement.{u} := by
  have hEulerLattice : LatticeReductionEulerCharacteristicStatement.{u} :=
    latticeReductionEulerCharacteristicReduction finiteLocallyConstantGenericIso
      (latticeReductionModelReduction monodromyLatticeEulerCharacteristic)
  have hModel : LisseTorsionModelStatement.{u} :=
    lisseTorsionModelReduction lisseLatticeReduction latticeReductionRank latticeReductionSwan
      hEulerLattice
  exact adicEulerPoincareReduction torsionEulerPoincare localTermsStatement
    zeroExtensionLocalTerms hModel curveLocalizationEulerCharacteristic

end Langlands.Henniart.Laumon
