# Vanishing of local Fourier transforms in the slope ranges

Let \(k\) be a finite field, \(E=\overline{\mathbf Q}_{\ell}\) for
\(\ell\ne\operatorname{char} k\), and \(\psi\) a nontrivial additive
character of \(k\) with values in \(E\). The input \(V\) is an
arithmetic lisse \(E\)-sheaf on the punctured henselian trait at the
source infinity. `localFourierInputSlopes` applies the Library's
`slopeSupport` to the finite-dimensional representation of the geometric stalk
from `fieldMonodromyRepresentation`. Restriction along
`completionRestriction k` supplies the action of the absolute Galois
group of the completed end \(k((t))\), whose upper ramification
groups define the slope summands.

- `LocalFourierInfinityZeroVanishingStatement` states that
  \(\mathcal F^{(\infty,0')}_\psi(V)=0\) if the slope support of
  \(V\) is contained in \([1,\infty)\). Its second clause states the
  exchanged result \(\mathcal F^{(\infty',0)}_\psi(V)=0\) for a lisse
  input at \(\infty'\) with the same bound.
- `LocalFourierInfinityInfinityVanishingStatement` states that
  \(\mathcal F^{(\infty,\infty')}_\psi(V)=0\) if the slope support of
  \(V\) is contained in \(({-\infty},1]\). Its second clause states
  \(\mathcal F^{(\infty',\infty)}_\psi(V)=0\) for a lisse input at
  \(\infty'\) with that bound.

The conclusions use `IsZero` on the stalk modules of the named local
transforms. For an exchanged clause the primed line is the source.
The punctured end spectra and the coordinate expressions for the
pairing are the same in these coordinates, so the exchanged clauses
use the same Lean transforms with the primed source labels.

Both statements are from Laumon (2.5.4), printed p. 167. In the proof,
the Katz–Gabber canonical extension `canonicalExtension` at infinity
supplies a global lisse sheaf on the punctured affine line with tame
monodromy at zero, as in (2.2.2.2), printed p. 157.
For the lower bound the cited finite-target vanishing and the
local–global comparison are (2.3.2.3)(ii) and (2.4.2.1)(ii). For the
upper bound the generic-rank calculation (2.3.1.1)(i), the
decomposition (2.3.3.1)(iii) and (2.4.2.1), and the tame rank formula
from (2.5.3) account for the vanishing by dimensions. [Laumon 1987,
(2.5.4), printed p. 167](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## External declarations

The following weil-conjectures declarations occur in the types or
values of this module, including inferred instances. Under
`#print axioms`, `CategoryTheory.MonObj.Γ` depends on no axioms and
every other one reports `propext`, `Classical.choice` and
`Quot.sound`. Both proposition declarations report the same three
axioms.

- `AddCommGrpCat.monoidalCategory`
- `AddCommGrpCat.monoidalClosed`
- `AddCommGrpCat.monoidalPreadditive`
- `AddCommGrpCat.symmetricCategory`
- `AlgebraicGeometry.ProEtale.LisseSheaf`
- `CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall`
- `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall`
- `CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall._proof_1`
- `CategoryTheory.MonObj.Γ`
- `CategoryTheory.MonObj.Γ.instRing`
- `CategoryTheory.Sheaf.monObj_sheafCompose_obj`
- `CategoryTheory.Sheaf.monoidalPreadditive`
- `Profinite.padicAlgClCondensedRing`
- `Profinite.padicAlgClRingObj`
- `Profinite.padicIntegersRingObj._proof_1`
- `Profinite.padicIntegersRingObj._proof_2`
- `SheafOfModules.RingedCoefficientProjection.cachedWeakSheafifyModules`
- `_private.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Finite.FiniteModelStratumFiltration.0.essentiallySmallSelfInstance`
