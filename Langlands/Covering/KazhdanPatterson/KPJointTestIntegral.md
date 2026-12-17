# Local operator products as a single integral

Let $S$ be finite. For $i\in S$ take a local group $G_i$ with Haar
measure $m_i$, a Schwartz–Bruhat test $f_i$, and a homomorphism
$j_i:G_i\to A$. Suppose the action $\pi$ of $A$ on a complex Hilbert
space is isometric and each local orbit map is continuous. Assume the
Haar measures are sigma finite and the groups have second countable
Borel topologies.

`kpFiniteTestProduct.integral_ordered` identifies the product of the
local operators on $x$ with the integral for the product measure of

$$
  \left(\prod_i f_i(y_i)\right)\pi\left(j_{i_1}(y_{i_1})\cdots j_{i_s}(y_{i_s})\right)x,
$$

using `Finset.univ.toList` for both orders. This keeps the formula valid
without commutation of the images. If a homomorphism $J$ on the product
restricts to every $j_i$ on the corresponding single coordinate,
`kpFiniteTestProduct.integral` replaces the group element by $J(y)$.
The proof of `ordered_eq` checks the product of single-coordinate
inclusions at each coordinate before applying $J$.

The integral calculation comes from Fubini's theorem. `kpFiniteTestListVector`
defines the weighted orbit vector recursively on `List.TProd`. Its norm
at the induction step is the product of the new scalar norm and the
previous vector norm. Strong measurability follows by joint continuity
of the local action, using its uniform isometry bound. This gives
integrability, so the inner integral commutes with each bounded translation.
Finally the measurable equivalence between the iterated product and the
function space preserves the measures by their values on rectangles.
