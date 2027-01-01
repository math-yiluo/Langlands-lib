# Normalized coefficients of one ordered orbital equation

`PacketTable.Orbital.Datum.OrderedCoefficientsStatement` compares the
weights of [measured orbits](OrderedDescent.md) with those of the
[rational datum](PacketMatching.md) over a nonarchimedean local field of
characteristic zero. This internal calculation uses the normalization of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.4, pp. 34–35. The application to ordered factors is motivated
by AGIKMS, arXiv:2410.13504v3, §5.4, pp. 102–103.

Take a row $\delta$ in `m.N.rows m.E`. Write $d_X$ and $d_H$ for the
square roots of the absolute moving determinants in the twisted source
and ordinary target. The source includes moving toral directions.
`fibre` uses the rational pair $x_i$ selected by `C.source` for each
occurrence $i$, and the unit
$$k_\delta=C.\mathrm{scale}(\delta)/d_H(\bar\delta).$$
The denominator is nonzero by regularity. In particular the unit is
defined even when the rational matching locus is empty.

`reduced` is the scalar of the datum times
$(\Delta_I^{\mathrm{new}}\Delta_{III})^{-1}\Delta_{II}$. Its complex
value equals `m.N.twistRoot` times the MW factor by `m.normalized`.
The first two assertions say that this unit-valued function has the
prescribed relative factor and that adjusting the datum by $a$ multiplies
it by $a$. In the [ambient chart](AubertOrderedAtlas.md) use `rowDatum`,
whose adjustment is the inverse of `tensorRatio`. In the
[Levi chart](AubertMeasuredLevis.md) use `entry.m` directly.

`SourceOrbits` and `ProductTarget` identify the quotient measures and
integrands. They give raw source weight
$C.\mathrm{scale}(\delta)\,\mathrm{reduced}(x_i)d_X(p_i)/d_H(\bar\delta)$
and raw ordered product weight $C.\mathrm{scale}(\delta)$. The source
uses the full stabilizer, so the inverse component index in the formula
with neutral integrals is already accounted for, as in
[MatchingSum](../SimultaneousTransfer/MatchingSum.md). No measure changes
are made here.

`Discriminants` requires the source orbit multiplier to be $d_X(p_i)$ and
the product of the positive and negative multipliers to be
$d_H(\bar\delta)$ for each pair. The last assertion, expressed through
`Fibre.Reads`, gives the normalized source coefficient
$k_\delta\,\mathrm{reduced}(x_i)$ and normalized product coefficient
$k_\delta$. It does not require either individual target weight to equal
its multiplier. The geometric identification of the orbit discriminants
and the choice of the absolute factor are inputs.
