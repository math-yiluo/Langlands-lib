import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.Instances.GeneralLinear
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.Instances.Similitude

/-!
# Connected real points of `GL_n(ℝ)`, `GL_n(ℂ)`, `U(p, q)` and the Harris similitude group

This module states, and does not prove, that the linear real reductive groups

* `glReal n` (`GL_n(ℝ)`) and `glComplex n` (`GL_n(ℂ)`) of
  `Langlands.Representation.RealReductive.Instances.GeneralLinear`,
* `unitaryGroup n p` (`U(p, n - p)`, and `U(n)` for `n ≤ p`) and `clozelNoncompactUnitary n`
  (`U(n - 1, 1)` for `n ≥ 1`, the trivial group for `n = 0`) of
  `Langlands.Representation.RealReductive.Instances.Unitary`,
* `harrisSimilitude D C` (the real points of the unitary similitude group of Harris's unitary
  data, Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*
  (1992), §1, printed pp. 654–655) of
  `Langlands.Representation.RealReductive.Instances.Similitude`,

have connected real points in the sense of
`Langlands.RealReductive.RealReductiveGroup.IsConnectedRealPoints`: the image of the group is
its hull, and every polynomial function vanishing on the identity component of the hull
vanishes on the hull.

For `GL_n(ℝ)` the identity component of the hull is a non-empty open subset of `M_n(ℝ)`; for
`GL_n(ℂ)` and `U(p, q)` the hull is connected; for the Harris similitude group the hull is the
group of real points of a connected algebraic group over `ℝ`, and the identity component of
the real points of such a group is Zariski dense in it (Borel, *Linear Algebraic Groups*,
2nd ed. (1991), Corollary 18.3, printed p. 220, with the finiteness of the number of connected
components of a real algebraic set).

The generic `similitudeReal σ h` is not covered: for an involution of the first kind the
similitude group can be a disconnected algebraic group, and then `similitudeReal σ h` can fail
to have connected real points and to be of inner type (the paired Markdown page gives an
example).
-/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Shimura

universe u v w

/-- **`GL_n(ℝ)` has connected real points**: for every `n`, `glReal n` satisfies
`IsConnectedRealPoints`. The identity component of `GL_n(ℝ)` is a non-empty open subset of
`M_n(ℝ)`, and a polynomial vanishing on a non-empty open subset of `M_n(ℝ)` vanishes. -/
def GLRealConnectedRealPointsStatement : Prop :=
  ∀ n : ℕ, (glReal n).IsConnectedRealPoints

/-- **`GL_n(ℂ)` has connected real points**: for every `n`, `glComplex n` satisfies
`IsConnectedRealPoints`. The group `GL_n(ℂ)` is connected, so its hull is its own identity
component. -/
def GLComplexConnectedRealPointsStatement : Prop :=
  ∀ n : ℕ, (glComplex n).IsConnectedRealPoints

/-- **`U(p, q)` has connected real points**: for all `n p : ℕ`, `unitaryGroup n p` (the group
`U(p, n - p)` for `p ≤ n` and `U(n)` for `n ≤ p`) satisfies `IsConnectedRealPoints`. The group
is connected (its Cartan fixed subgroup `U(p) × U(q)` is connected and `G = K exp 𝔭`), so its
hull is its own identity component. -/
def UnitaryGroupConnectedRealPointsStatement : Prop :=
  ∀ n p : ℕ, (unitaryGroup n p).IsConnectedRealPoints

/-- **`U(n - 1, 1)` on the carrier of the noncompact real place has connected real points**:
for every `n`, `clozelNoncompactUnitary n` satisfies `IsConnectedRealPoints`. For `n ≥ 1` the
group is `U(n - 1, 1)`, connected for the same reason as in
`UnitaryGroupConnectedRealPointsStatement`; for `n = 0` it is the trivial unitary group of the
empty form, whose hull is a single point. -/
def ClozelNoncompactUnitaryConnectedRealPointsStatement : Prop :=
  ∀ n : ℕ, (clozelNoncompactUnitary n).IsConnectedRealPoints

/-- **The Harris similitude group has connected real points** (Kottwitz 1992, §1, printed
pp. 654–655; Borel 1991, Corollary 18.3, printed p. 220): for Harris's unitary data
`D : CentralSimpleUnitaryData E F A n` and signature charts
`C : HarrisSignatureCharts D.toSecondKindInvolution n Φ`, with the binders and universes of
`harrisSimilitude`, the group `harrisSimilitude D C` satisfies `IsConnectedRealPoints`, with
`Module.Finite ℚ A` given by `D.finite_rat`. Its hull is the group of real points of the
unitary similitude group of the involution `D.rationalInvolution` of the second kind, a
connected algebraic group. -/
def HarrisSimilitudeConnectedRealPointsStatement : Prop :=
  ∀ {E : Type u} {F : Type v} {A : Type w}
    [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    [Algebra E F] [Algebra.IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ),
    letI : Module.Finite ℚ A := D.finite_rat
    (harrisSimilitude D C).IsConnectedRealPoints

/-- **The instances have connected real points** (Borel 1991, Corollary 18.3, printed
p. 220; Kottwitz 1992, §1, printed pp. 654–655): `GL_n(ℝ)`, `GL_n(ℂ)`, `U(p, q)`,
`clozelNoncompactUnitary n` (`U(n - 1, 1)` for `n ≥ 1`, on the carrier of the noncompact real
place), and the Harris similitude group satisfy
`IsConnectedRealPoints`. It is the conjunction of `GLRealConnectedRealPointsStatement`,
`GLComplexConnectedRealPointsStatement`, `UnitaryGroupConnectedRealPointsStatement`,
`ClozelNoncompactUnitaryConnectedRealPointsStatement` and
`HarrisSimilitudeConnectedRealPointsStatement`. The generic `similitudeReal σ h` is not
covered. -/
def InstancesConnectedRealPointsStatement : Prop :=
  GLRealConnectedRealPointsStatement ∧ GLComplexConnectedRealPointsStatement ∧
    UnitaryGroupConnectedRealPointsStatement ∧
    ClozelNoncompactUnitaryConnectedRealPointsStatement ∧
    HarrisSimilitudeConnectedRealPointsStatement.{u, v, w}

end Langlands.RealReductive
