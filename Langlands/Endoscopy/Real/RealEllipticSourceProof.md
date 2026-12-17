# The centralizer of a normalized odd real Weil parameter

`Langlands.Endoscopy.Real.realEllipticSource` proves
[`RealEllipticSourceStatement`](RealEllipticSourceStatement.md). For a finite
set $I$, distinct positive weights $k_i$ and either axis sign $s$, the
centralizer of `parameter k s` in `Proper I s` is isomorphic to
$\{\pm1\}^I$. The isomorphism sends $a$ to the transformation
$$
 ((x_i,y_i)_{i\in I},u)\longmapsto ((a_ix_i,a_iy_i)_{i\in I},u).
$$

## Separating the lines

`commutes_block` removes the determinant normalization. By `parameter_cancel`,
multiplying the normalized action by the same scalar sign again recovers the
block action. Every complex linear map commutes with that scalar.

In `coordinates`, the distinguished line has weight $0$ and the two coordinate
lines of plane $i$ have weights $k_i$ and $-k_i$. Positivity and injectivity
make these signed weights pairwise distinct. On the complex subgroup a line
of weight $m$ has character $\chi_m(z)=(z/\bar z)^m$ by `on_complex`.
For $m\ne n$, `angular_separates` chooses a point $t$ of the unit circle with
$t^{2(m-n)}=-1$, using surjectivity of a nonzero integer power map. Since
$t/\bar t=t^2$, the two characters differ at $t$.

Let $F$ be the matrix in these coordinates of an element of the centralizer.
Applying commutation to the coordinate vector in column $l$ and reading row
$i$ gives
$$
 \chi_{m_l}(z) F_{il}=\chi_{m_i}(z) F_{il}.
$$
For $i\ne l$ the separating point forces $F_{il}=0$. Thus $F$ is diagonal.
`commutes_torus` concludes that it commutes with every reciprocal diagonal
action $D(b)$, which scales plane $i$ by $(b_i,b_i^{-1})$ and fixes the axis.

## From the torus to the signs

The lemma `torus` uses `preserves_iff` and `LinearEquiv.coe_det` to express
[`realEllipticComponent`](RealEllipticComponentProof.md) in terms of the
bilinear isometries defining `Proper I s`. Its nonzero coefficient condition
holds because $s$ is an integer unit. The comparison identifies the proper
isometries commuting with every $D(b)$ with the set of all $D(b)$. In this
step preservation of the form forces each pair of multipliers to have product
one, so the determinant is the axis multiplier and forces it to be one.

In `exhaustion`, write the given element as $D(b)$. The block action at $j$
swaps the coordinates of each plane. Testing commutation on the vector with
all pairs $(1,1)$ and axis coordinate zero gives $b_i=b_i^{-1}$. Hence
$b_i^2=1$, and `diagonal_sign` identifies the action with `signScale a` for
the corresponding tuple of integer units.

Conversely, each sign is its own inverse, so `realization` uses the other
inclusion of `torus` to obtain a proper isometry. Its scalar action on each
plane commutes with the linear Weil action there. It fixes the axis and
commutes with the overall normalizing scalar as well.

Composition multiplies the signs pointwise. Evaluating on the same vector
of pairs $(1,1)$ recovers every sign, giving injectivity. The exhaustion
argument gives surjectivity. When $I$ is empty the determinant still fixes
the axis, and the unique empty tuple acts by the identity.

## Relation to real endoscopy

This calculation applies to one odd factor of the parameter in
[`EllipticBlockWeil`](RealEllipticBlockWeilStatement.md). The factorization
and stable character occur in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
Appendix E.1, pp. 195–196, (ECR), items (3)–(4)](https://arxiv.org/abs/2410.13504v3).
[Kaletha–Mezo, §6.1, pp. 37–38](https://arxiv.org/abs/2605.06922v1) state
discreteness of the endoscopic parameter on p. 37. Their proof of Lemma 6.2.1
on p. 38 also uses the maximal torus centralizing the complex subgroup.
The explicit sign formula here follows from the odd block model. The packet
and character identities lie outside this calculation.
