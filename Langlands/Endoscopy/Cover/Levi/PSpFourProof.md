# When restriction or summation identifies two orbits

`Langlands.Endoscopy.Cover.pSpFourExample` proves
[`PSpFourExampleStatement`](PSpFour.md) in the integral coordinates of
T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. 148 (2026), §6.5, p. 1285. The fibre identity uses the
restriction map of Fact 6.1.7(2), p. 1280. The source is
`kaletha-tori-double-covers-2026` (SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

## The two lattices for each reflection

In both cases the coroot functional takes the value $2$ on the Levi root.
Substituting into $v\mapsto v-h(v)\alpha$ gives the following involutions.

* For $\alpha=e_1$, `signChange` gives $(x,y)\mapsto(-x,y)$. The fixed
  weights satisfy $x=0$, so they are precisely $\mathbb Z e_2$.
  Restriction to the centre is the second projection, with kernel
  $\mathbb Z e_1$ and lifts $k\mapsto(0,k)$.
* For $\alpha=e_2-e_1$, `swapCoords` gives $(x,y)\mapsto(y,x)$. The fixed
  weights form the diagonal $\mathbb Z(e_1+e_2)$. The additive map
  $(x,y)\mapsto x+y$ has lifts $k\mapsto(k,0)$. Its kernel consists of
  the pairs $(-y,y)=y(e_2-e_1)$.

Thus each restriction identifies the quotient by the Levi root lattice
with $\mathbb Z$. The proofs `firstCalculation` and `secondCalculation`
use coordinate simplification and integer linear arithmetic for these claims.

## Orbits and fibres

For each Levi, six roots remain after deleting $\pm\alpha$. The proof
uses `decide +kernel` to check that reflection preserves this set and to
compute the distinct sets $\{v,s(v)\}$. A fixed root contributes once.
Each of the positive orbits below has a negative orbit with both labels
negated, giving four orbits in each case.

| Levi root | Orbit | Restriction | Orbit sum |
|---|---|---|---|
| $e_1$ | $\{e_2\}$ | $1$ | $e_2$ |
| $e_1$ | $\{e_2-e_1,e_2+e_1\}$ | $1$ | $2e_2$ |
| $e_2-e_1$ | $\{e_1,e_2\}$ | $1$ | $e_1+e_2$ |
| $e_2-e_1$ | $\{e_1+e_2\}$ | $2$ | $e_1+e_2$ |

The finite checks compare the integer average `restriction` with the
restriction of every member. They compute its image and sum both the orbit
labels and the individual roots in each fibre. For the first Levi the fibre
at $1$ has total $3e_2$. For the second Levi the fibres at $1$ and $2$
each have total $e_1+e_2$. The corresponding negative fibres have the
opposite totals.

Finally `Finset.card_image_iff` reduces injectivity on the four orbits to
whether the image has size four. The restriction and sum images have sizes
$2$ and $4$ for the first Levi, and $4$ and $2$ for the second. The two
positive rows for each Levi already exhibit the collision in the smaller
image.
