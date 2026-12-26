# The two positive factors of case (c) from charted keys

The module `Langlands.Endoscopy.CoTempered.MixedChartedAmbient` contains one open statement,
`MixedAmbientFamily.ChartedAmbientStatement` (universes `u g r i o t v k a uc ul m`, in
this order). It defines the predicate `MixedAmbientFamily.PositiveRows` used in the
conclusion. This file states the result and does not prove it.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3 (cited as AGIKMS), §7.6,
case (c) of the final induction step of the proof of (⋆). The ambient comparison of that
case compares, at the positive factors of the labels, the twisted characters of `π̃_ψ` and
`π̃_ψ̂` on `GL_N(E) ⋊ θ` through one twisted endoscopic transfer, with the sign `β(ψ)` of
§4.1, which is defined by `D(π̃_ψ) =_θ β(ψ) π̃_ψ̂` and lies in `{±1}`. The comparison also
uses the compatibility of twisted endoscopic transfer with Aubert duality (B. Xu, *On
Mœglin's parametrization of Arthur packets for p-adic quasisplit Sp(N) and SO(N)*,
Canad. J. Math. 69 (2017), Appendix A, (A.1)), applied to `π̃_ψ`.

## The two families

Let `p` present the target `x` and `move` identify the component labels of `y` with those
of `x`. At `0` we use the whole family `Y₀.X` of `Y₀ : MixedSplit.Family lift A₀ G`. At
`s₁ = move.symm (p.component p.flipAll)` we use `fun j : Fin Y₀.m => Y₀.X j.castSucc`.
This removes the last member and retains the mixed member `Y₀.X Y₀.k.castSucc`. Thus,
when the member dimensions are positive, both families have positive degree. For a hatted
family the positivity condition is the first conjunct of the second part of
`MixedMarkedSplit.Hatted`. The lemma `MixedAmbientFamily.shape` gives the required
`MixedOperators.Shape` of the mixed member under its block hypotheses.

For either family `Z`, let `a` and `b` be the positive keys of `y` and `x` at the
corresponding labels. The predicate `PositiveRows` asserts all of the following.

- `Z` has a GL matching at `a` and its swap has a GL matching at `b`.
- There exists a `MixedKeyRows.RowPair` for these families at these keys.
- For every such pair `P`, there exists a `KeyChange` `Y` with sign `P.β` such that
  `P.β ^ 2 = 1` and `J.PrincipalAubert a Jd (J.L a).extendedTheta Y.twisted`.

The square identity formalizes the sign condition of AGIKMS §4.1. Quantifying over
every pair lets one use the sign of the very rows chosen for the scalar calculation.

## The principal Aubert identity

Let `a` be the positive key of `y` at the label and `b` the positive key of `x` at its image
under `move`. `Kc.twisted β f` is `β` times the twisted character at `b` of the test
function `f` pulled back along the change of charts `ChartedKeys.change`. So
`Kc.twisted P.β` is `β(ψ) Θ_{π̃_ψ̂}` read in the coordinates of `a`. The identity
`J.PrincipalAubert a Jd (J.L a).extendedTheta (Kc.twisted P.β)` says the following. Let
`v` be a finite virtual character of the group of `a` that agrees with the twisted
character `Θ_{π̃_ψ}` of `a` on every principal matching pair. Then the dual of `v` under
`Jd` agrees with `Kc.twisted P.β` on every principal matching pair. Since
`D(π̃_ψ) =_θ β(ψ) π̃_ψ̂`, the distribution `Kc.twisted P.β` is the twisted Aubert dual of
`Θ_{π̃_ψ}`. The identity is then Xu's (A.1) for `π̃_ψ` at `a`, with `Jd` as the Aubert
duality of the group of `a`. If `Θ_{π̃_ψ}` is the transfer of `v`, then its twisted Aubert
dual is the transfer of the Aubert dual of `v`.

This principal Aubert identity is a hypothesis on the charts at each of the two
labels. In particular, the statement does not require the input key of the mixed
family to be the original key of a tempered swap.

## The statement

`ChartedAmbientStatement` assumes `ChartedKeyChangeStatement`, `TerminalSquareStatement`,
`ArthurRowStatement` and `MixedOrdinarySwapStatement`. It fixes a transfer system `J`,
a duality `Jd`, the presentation `p` and the additive equivalence `move`. The local data
include a continuous involution `σ` which is trivial exactly in the split case, an
invariant additive character `ψW`, and a map `cor` satisfying full correspondence.

It takes `Y₀` with the positivity and shape conditions above. The total degrees of the
two families must equal the degrees of their respective positive target keys. In each
case the source and target parameter groups agree. At each pair of keys the statement
takes `MixedKeyRows.ChartedKeys` for the indicated family and a normalized matching
datum, with second countability of the GL and connected groups on both sides. It
assumes the principal Aubert identity for `Kc.twisted P.β` for every row pair `P`
of the corresponding family.

The conclusion is the conjunction of `PositiveRows` for the whole family at `0` and
`PositiveRows` for the shorter family at `s₁`. It concerns only those positive factors.

Each label has its own normalized matching datum, over its own base field and groups. The
twisted general linear groups at the two labels are in general different. Their degrees are
the total degrees of `Y₀` and of `Y₀` without its last member.
