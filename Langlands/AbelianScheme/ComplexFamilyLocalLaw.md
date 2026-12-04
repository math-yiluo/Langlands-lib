# Local group laws of complex abelian families

The module `Langlands.AbelianScheme.ComplexFamilyLocalLaw` works with an abelian scheme
`A : AbelianScheme S.left` over a complex base `S : Over ComplexBase`, its total space
`complexAbelianTotal A` (the scheme `A.X` viewed over `ℂ`) and its fibres
`complexAbelianFiber A q` at complex points `q` of `S`, all as defined in
`Langlands.AbelianScheme.ComplexPeriodFamiliesStatement`. It relates the group law of the
fibres to morphisms of the total space, and then writes the group law of the fibres near the
zero point over a point `p` in adapted chart coordinates, as a family of local commutative
group laws over the base in the sense of `Langlands.Analysis.LocalGroupLawExponential`. All
point sets carry the Library's point topology `rationalSchemeTopology`.

## The total space and its fibres

- `proj : complexAbelianTotal A ⟶ S` is the structure morphism, `zeroSec : S ⟶
  complexAbelianTotal A` the unit section (`zeroSec_proj`), `mulTot` the group law of `A` on
  the fibre product of `proj` with itself (in the notation `fiberProd` of
  `PointManifold.Analytic.RegularC2Families`), and `nsmulTot n` multiplication by `n`, the
  morphism `(𝟙 A.X) ^ n` of the group scheme.
- `fiberIncl A q` is the first projection of the fibre `A ×_S Spec ℂ` into the total space;
  `fiberPoint_eq` says that `complexAbelianFiberPoint A q` is composition with it.
- `fiberPoint_proj`: points of the fibre over `q` lie over `q`; `fiberPoint_injective`: the map
  from fibre points to points of the total space is injective; `exists_fiberPoint`: every point
  `z` of the total space with `z ≫ proj A = q` comes from the fibre over `q` (by the universal
  property of the pullback).
- `toFiber A q z` is this fibre point, and `0` when `z` does not lie over `q`;
  `fiberPoint_toFiber` and `toFiber_fiberPoint` say that it inverts
  `complexAbelianFiberPoint A q` on points over `q`.
- `toBase A q` is the Library's group isomorphism `GroupScheme.baseChangePointsEquiv` from
  points of the base-changed group scheme to points of `A` with values in the base change of
  the test scheme; `toBase_left` identifies its underlying morphism with the fibre point. From
  `toBase_add`, `toBase_zero` and `toBase_nsmul` follow `fiberPoint_add` (the sum of two fibre
  points is their pair followed by `mulTot`), `fiberPoint_zero` (`0` maps to `q ≫ zeroSec A`),
  `fiberPoint_nsmul` (`n • x` maps to the image of `x` followed by `nsmulTot n`) and
  `toFiber_proj_zeroSec`.
- `continuous_fiberPoint`: `complexAbelianFiberPoint A q` is continuous from the fibre's point
  topology `complexPointTopology` to the point topology of the total space, as composition with
  the morphism `fiberIncl A q` (the Library's `continuous_rationalSchemePointMap`).

## Adapted coordinates near the zero point of a fibre

`ChartData A p` consists of point charts `cS : PointChart S m` with `p` in its source and
`cA : PointChart (complexAbelianTotal A) n` with `p ≫ zeroSec A` in its source, in the sense
of `PointManifold.Analytic.PointCharts`. `nonempty_chartData` constructs one when `S` is smooth
over `ℂ` (`exists_pointChart` for `S` and for the total space, which is smooth over `ℂ` as a
composition of smooth morphisms).

For `D : ChartData A p`:

- `D.f` and `D.sec` are the projection and the zero section in chart coordinates, and
  `D.s₀` the coordinates of `p` (`ofCoord_s₀`). `D.sub : SectionedSubmersion D.f D.sec D.s₀`:
  both are `C²` (the regular families `cA.ofCoord ≫ proj A` and `cS.ofCoord ≫ zeroSec A`, by
  `RegularC2At.contDiffAt_toCoord`), and `D.f (D.sec s) = s` near `D.s₀` because `zeroSec_proj`.
- `D.K` is the fibre space of the adapted chart `D.sub.chart` of
  `Langlands.Analysis.SubmersionAdaptedChart`. `D.Pt x` is the point of the total space with
  adapted coordinates `x : ℂ^m × K`, and `D.crd z` the adapted coordinates of a point `z`.
  `Pt_center`, `regularC2At_Pt` (`D.Pt` is a regular `C²` family at `(D.s₀, 0)`),
  `eventually_Pt_proj` (`D.Pt (s, a)` lies over `cS.ofCoord s`), `eventually_Pt_zero`
  (`D.Pt (s, 0)` is the zero point over `cS.ofCoord s`), `eventually_Pt_crd`,
  `eventually_crd_Pt` and `crd_fst` record the chart identities near the centre.
- `D.pt q a` is the point of the fibre over `q` with fibre coordinate `a ∈ K`, and
  `D.fpt (s, a)` its image in the total space over `cS.ofCoord s`. Near `(D.s₀, 0)`,
  `D.fpt = D.Pt` (`eventually_fiberPoint_pt`, `eventually_fpt_eq`), so `D.fpt` is regular
  (`regularC2At_fpt`); `eventually_pt_zero` says that coordinate `0` gives the zero of the
  fibre.
- `D.sumPt (s, a, b)` is the image in the total space of the sum of the fibre points with
  coordinates `a` and `b` over `cS.ofCoord s`, and `D.law s a b` the fibre coordinate of this
  sum: the group law of the fibres in adapted coordinates.

## Regularity and the group law axioms

From here on `S` is separated over `ℂ`.

- `regularC2At_fiberPair`, `regularC2At_sumPt`: by `fiberPoint_add`, `D.sumPt` is the pair of
  the two regular families `D.fpt (s, a)` and `D.fpt (s, b)` in the fibre product, followed by
  the morphism `mulTot A`. The pair is regular by `RegularC2At.fiberPair` (this uses that `S`
  is separated), and composition with a morphism keeps regularity.
- `contDiffAt_law`: `(s, a, b) ↦ D.law s a b` is `C²` at `(D.s₀, 0, 0)`, by
  `RegularC2At.contDiffAt_toCoord` for `D.sumPt` and the regularity of the adapted chart.
- `eventually_pt_law`: near `(D.s₀, 0, 0)`, `D.pt q (D.law s a b) = D.pt q a + D.pt q b`
  for `q = cS.ofCoord s`.
- `isLocalCommGroupLaw : IsLocalCommGroupLaw D.law D.s₀`: the law is `C²`, has `0` as a right
  unit near the centre, is commutative (exactly, since the fibre groups are commutative) and
  associative near the centre (from `eventually_pt_law` applied twice and associativity in the
  fibres).
