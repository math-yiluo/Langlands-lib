# A measure criterion for the rational unipotent induction matrix

`UnipotentInducedMeasureStatement` is a derived step in the ordinary change of
places calculation in Arthur, *A stable trace formula I*, §2, pp. 30–34.
It addresses the support and normalization of the constant-term matrix when
its rows can be represented by induced measures.

Fix a Levi induction, a family of measured rational lifts on the Levi indexed
by $y$, and a bound for unipotent elements outside the places of interest.
In the target component `targetIndex` of each lift, take a finite indexing of
the classes `UnipotentIndices` of rational unipotents up to conjugacy over the
chosen places. Equip their pure representatives with quotient measures and
ratios to the orbital basis as in `UnipotentIndices.Ratios`.

`RadicalMeasure` requires a positive, conjugation invariant, sigma-finite
Borel measure on the target height domain. Integration of each target test
must give the measured Levi orbital integral on every corresponding constant
term. For almost every point, its conjugacy class `targetClass` in that
domain, before central translation, must meet a parabolic radical translate
of the rational unipotent factor of the Levi lift on a set of parameters
with nonempty interior. The criterion assumes these measures and properties.
It does not construct a parabolic integral or establish this open intersection
for such an integral. In particular the positive representation of the row
is an explicit hypothesis even for lifts carrying a central factor.

The conclusion gives nonnegative real weights $c_{yb}$, nonzero exactly on
the classes of nonzero mass, integrability of every target test, and the
expansion of the measured constant-term row in the chosen orbital integrals.
With semisimple support for induction, multiplying the unipotent restriction
coefficients by the source ratio gives the sum of the target coordinates
weighted by $c_{yb}$. Every nonzero unipotent restriction coefficient then
has an orbital index with the indicated open intersection modulo the center.
For levels hyperspecial outside the chosen places and any complete finite
family $P$ of measured lifts indexed bijectively by rational unipotent labels,
the measured constant-term identities hold for a matrix precisely when its
entries are

$$
 b_{yx}=\frac{Q.\mathrm{ratio}(y)}{P.\mathrm{ratio}(x)}
  \operatorname{res}_{\Gamma}(\gamma_{P,x},\gamma_{Q,y}),
$$

where $\gamma$ denotes the orbital basis index of the corresponding lift.
The positivity assertion concerns the original pure target representatives.
