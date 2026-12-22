# Haar decompositions and covolumes on the norm-one rational quotient

`Langlands.Stabilization.Elliptic.adelicVolume` proves
[`AdelicVolumeStatement`](AdelicVolume.md). Fix a connected reductive group
$G$ over a number field $F$. Write $X = X^*(G)_F$ for its group of rational
characters, $\log : G(\mathbb A) \to \operatorname{Hom}(X,\mathbb R)$ for the
character logarithm `characterLog`, and $G(\mathbb A)^1$ for its kernel
`normOneSubgroup`.

## Charts

The proof works with a `LogChart`. It consists of an integral basis
$b_1,\dots,b_r$ of $X$ and a continuous map $s : \mathbb R^r \to G(\mathbb A)$
with $\log(s(v))(b_i) = v_i$. The map $s$ need not be a homomorphism. Every
`AdelicVolume` datum gives a chart, `AdelicVolume.toChart`.

For a chart $C$, the coordinates $C(g)_i = \log(g)(b_i)$ form an additive map
$G(\mathbb A) \to \mathbb R^r$ whose kernel is $G(\mathbb A)^1$
(`mem_normOne_of_coords_eq_zero`). This uses that a homomorphism on $X$ is
determined by its values on a basis (`characterLog_eq_sum`). The norm-one part of
$g$ is $s(C(g))^{-1} g$. These give the homeomorphism
`LogChart.chart` from $\mathbb R^r \times G(\mathbb A)^1$ onto $G(\mathbb A)$, sending
$(v,h)$ to $s(v)h$ with inverse $g \mapsto (C(g), s(C(g))^{-1}g)$.

For a second chart $D$, the $D$-coordinates of $s_C(v)$ are given by the
integral matrix that expresses the basis of $D$ in that of $C$
(`coords_lift_eq`, `basisChange`). Two integral bases have equal cardinality
(`Module.Basis.indexEquiv`), and their change-of-basis matrices are mutually
inverse integer matrices. So this matrix has determinant $\pm 1$. Lebesgue
measure is therefore invariant under $v \mapsto a + Mv$ (`volume_basisChange`,
from `addHaar_preimage_linearMap` and translation invariance).

## The product formula

Let $\nu$ be an s-finite left invariant measure on $G(\mathbb A)^1$, and push
$\mathrm{vol} \times \nu$ forward through the chart of $C$. The lemma
`map_chart_preimage` computes the mass of one kind of set: the points $x$ such
that $g x$ has $D$-coordinates in $B$ and $D$-norm-one part in $A$. That mass
is $\mathrm{vol}(B)\,\nu(A)$. The proof uses Fubini (`Measure.prod_apply`). For
fixed $v$, the point $g s_C(v) h$ has $D$-coordinates
$D(g) + M v$, independent of $h$. Its $D$-norm-one part is $k h$ for a fixed
$k \in G(\mathbb A)^1$. So the slice is either empty or the left translate
$k^{-1}A$, of mass $\nu(A)$. Integrating the indicator of
$\{v : D(g) + Mv \in B\}$ gives $\mathrm{vol}(B)\,\nu(A)$ by the invariance
above.

Two consequences follow:

- `isMulLeftInvariant_map_chart`: if $\nu$ is moreover σ-finite, the
  pushed-forward measure is left invariant. Pulled back by the inverse chart,
  each of its translates satisfies the product formula with $C = D$. So each
  translate agrees with $\mathrm{vol} \times \nu$ by uniqueness of product
  measures (`Measure.prod_eq`).
- `full_apply`: for any datum $m$ and any chart $D$, the full measure of
  $m$ takes the value $\mathrm{vol}(B)\, m^1(A)$ on the product sets of $D$,
  for measurable $B$ and $A$.

## Scaling

Suppose $n.\mathrm{full} = a \cdot m.\mathrm{full}$. Apply `full_apply` with
the chart of $n$ and the unit cube $B = [0,1]^r$. It gives
$n^1(A) = a\, m^1(A)$ for every measurable $A$ (`normOne_eq_smul`). The quotient
measure built from counting measure on $G(F)$ scales by the same factor
(`quotient_eq_smul`, from `LeftCosetSpace.quotientMeasure_smul`). Hence
$\operatorname{covol}(n) = a \operatorname{covol}(m)$ (`covolume_eq_smul`).

The norm-one measure of a datum is a Haar measure, so it is
$\lambda\,\mu_{\mathrm{Haar}}$ for the Haar scalar factor $\lambda > 0$. The
quotient measure is then $\lambda$ times `normOneRationalQuotientHaarMeasure`
(`quotient_eq_haarScalarFactor`). This measure is finite by
`connectedReductiveFiniteVolume` and nonzero by
`normOneRationalQuotientHaarMeasure_ne_zero`. This gives finiteness of the
quotient and $\operatorname{covol}(m) > 0$ (`isFiniteMeasure_quotient`,
`covolume_pos`).

`scaling` proves both directions for $c > 0$. If
$n.\mathrm{full} = c\, m.\mathrm{full}$, the covolumes scale by $c$. Conversely,
uniqueness of Haar measure gives $n.\mathrm{full} = \kappa\, m.\mathrm{full}$
with $\kappa$ the Haar scalar factor. Then
$\operatorname{covol}(n) = \kappa \operatorname{covol}(m)$, and positivity of
$\operatorname{covol}(m)$ forces $\kappa = c$.

## Existence

`exists_chart` builds a chart for a connected reductive $G$. Take a split
component $A$ of $G$ (`exists_isSplitComponent`) and a splitting of $A$. The
restriction of characters to $A$ is injective
(`characterRestrict_injective_of_centralSplitTorusCharacter`) and of finite
index (`characterRestrictionFiniteIndexStatement`). $X$ is free of finite rank
(`rationalCharacterLattice`); let $b$ be the basis `Module.finBasis`. Send
$v \in \mathbb R^r$ to the functional $\chi \mapsto \sum_i b^*_i(\chi)\, v_i$
on $X$, which is continuous in $v$. Then apply the continuous section
`PositiveRealTorus.logSection` of the logarithm through the positive real
points of $A$. By `characterLogHom_logSection`, this section has the prescribed
logarithm, so the coordinate condition holds.

`exists_adelicVolume` proves the decomposition. Given a Haar measure $dg$ and a
chart $C$, let $\nu$ be the Haar measure of $G(\mathbb A)^1$. Push
$\mathrm{vol} \times \nu$ forward through the chart of $C$. The result is left
invariant and finite on compacts, so it is $\kappa\, dg$. The scalar $\kappa$
is nonzero: by the product formula, the unit cube times $G(\mathbb A)^1$ has
mass $\nu(G(\mathbb A)^1) \neq 0$. The datum with full measure $dg$ and
norm-one measure $\kappa^{-1}\nu$ satisfies the product condition, by
`Measure.prod_smul_right` and `Measure.map_smul`.

Finally, given $v > 0$, decompose some Haar measure into a datum $m$ and set
$c = v / \operatorname{covol}(m)$. Then decompose the Haar measure
$c\, m.\mathrm{full}$ into a datum $n$. By scaling,
$\operatorname{covol}(n) = c \operatorname{covol}(m) = v$.
