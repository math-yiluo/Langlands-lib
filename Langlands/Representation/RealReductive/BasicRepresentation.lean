import Langlands.Representation.RealReductive.Levi
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.LimitOfDiscreteSeries

/-!
# Basic data of real reductive groups

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` and a parabolic pair `P` of `R`
with zero Levi group `M = P.zeroLeviSubgroup` (a real reductive group through `P.zeroLevi`),
this module defines

* `R_H.IsIrreducibleDiscreteSeries δ`, for a real reductive group `R_H : RealReductiveGroup 𝔸 H`:
  `δ` is irreducible, admissible for the maximal compact subgroup of `H`, and a discrete series
  (`IsDiscreteSeries`) for a Haar measure of `⁰H`;
* `P.IsBasicData δ ν`: `P` is cuspidal, `ν ∈ 𝔞_ℂ^*` is arbitrary, and `δ` is either an
  irreducible discrete series of `M` or a nondegenerate limit of discrete series of `M` that is
  unitary on `M` (after Clozel–Delorme 1990, printed p. 194, whose inducing data are the
  irreducible unitary nondegenerate limits of Knapp–Zuckerman);
* `P.IsFineBasicData δ ν`: basic data whose `δ` is a discrete series or a fine nondegenerate
  limit (Knapp–Zuckerman 1982, Part II, §12, printed p. 473); these are the data of the basic
  representations of Clozel–Delorme 1990, printed p. 194.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸]

namespace RealReductiveGroup

variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RealReductiveGroup 𝔸 H)

/-- **Irreducible discrete series**: `δ` is topologically irreducible (`IsIrreducible`),
admissible for the maximal compact subgroup `K_H` of `H` (`IsAdmissibleLC`), and for a Haar measure `μ` of `⁰H` it is unitary on
`⁰H` with square-integrable coefficients there (`IsDiscreteSeries`). Haar measures of `⁰H` are
proportional, so the condition does not depend on `μ`. -/
def IsIrreducibleDiscreteSeries (δ : HilbertRepresentation.{v, w} H) : Prop :=
  δ.IsIrreducible ∧ IsAdmissibleLC δ.action R.maximalCompact ∧
    ∃ (_ : MeasurableSpace R.zeroGroup) (_ : BorelSpace R.zeroGroup) (μ : Measure R.zeroGroup),
      μ.IsHaarMeasure ∧ IsDiscreteSeries R δ μ

end RealReductiveGroup

namespace ParabolicPair

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- **Basic data** `(P, δ, ν)` (after Clozel–Delorme 1990, printed p. 194): `P` is cuspidal
(`IsCuspidal`), `ν ∈ 𝔞_ℂ^*` is arbitrary, and `δ` is a Hilbert representation of
`M = P.zeroLeviSubgroup` that is either an irreducible discrete series of `M`
(`IsIrreducibleDiscreteSeries` for `P.zeroLevi`) or a nondegenerate limit of discrete series of
`M` (`IsNondegenerateLimit` for `P.zeroLevi`) that is unitary on `M` in its given norm
(`IsUnitary`). -/
def IsBasicData (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (_ν : P.ComplexDual) :
    Prop :=
  P.IsCuspidal ∧
    (P.zeroLevi.IsIrreducibleDiscreteSeries δ ∨
      (P.zeroLevi.IsNondegenerateLimit δ ∧ δ.IsUnitary))

/-- **Fine basic data** (Knapp–Zuckerman 1982, Part II, §12, printed p. 473; Clozel–Delorme
1990, printed p. 194): basic data `(P, δ, ν)` whose `δ` is fine, that is, an irreducible discrete
series of `M` or a fine nondegenerate limit of discrete series of `M` (`IsFineLimit` for
`P.zeroLevi`). -/
def IsFineBasicData (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual) :
    Prop :=
  P.IsBasicData δ ν ∧
    (P.zeroLevi.IsIrreducibleDiscreteSeries δ ∨ P.zeroLevi.IsFineLimit δ)

end ParabolicPair

end Langlands.RealReductive
