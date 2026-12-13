# Alternating products and matrix traces

For tuples of elements of a unital algebra over a field, `capelli K l r`
is the alternating multilinear map
\[
 x\longmapsto \sum_{\sigma}\mathrm{sgn}(\sigma)
 \prod_{i=0}^{n-1} l_i x_{\sigma(i)} r_i,
\]
with the factors taken in order. This form of the Capelli polynomial allows
separate multipliers on either side of each variable. It is natural under
algebra homomorphisms.

For matrices of size $m$ the polynomial vanishes if $n>m^2$, by evaluation
on injective tuples from the basis of matrix units. For $0<n\le m^2$ it
can produce any diagonal matrix unit $E_{aa}$. Given an injection listing
positions $(s_i,t_i)$, take $x_i=E_{s_i t_i}$, $l_i=E_{a s_i}$ and
$r_i=E_{t_i a}$. Each nonidentity permutation produces a zero factor,
while the identity gives a nonempty product of copies of $E_{aa}$.

The remaining identities are derived for use in detecting cocentre classes.
Write $L$ for the alternating product and sum over all replacements of a
single $x_i$ by $yx_i$. In any representation $\rho$ of size $m$ with
$m^2\le n$, `map_capelli_variation` shows that the image of this sum is
$m\operatorname{tr}(\rho(y))\rho(L(x))$. This follows by naturality and
the matrix calculation in `AlternatingTrace`.

Back in the original algebra, `exists_capelli_multiplier` represents the
cocentre class of the sum by $ty$ for a fixed $t$ independent of $y$.
Indeed, each ordered product has the form $byc$ by splitting at the varied
slot. Moving $c$ around the product yields $cby$ in the cocentre, so the
signed sum of the elements $cb$ works.
