# Fixed groupoid mass in rational coordinates

Fix an adelic orbit family, its Frobenius centralizer $A$, a degree cut
$D$ and a twist $j$ of degree zero. Assume Frobenius acts bijectively on
the principal subgroup and on the integral coset space. Assume the kernel
of the map on coinvariants is finite and there are finitely many pairs
$(c,\lambda)$ consisting of a matching tuple $c$ and a degree
$\lambda\in D.\mathrm{hits}(c)$.

For each place $v$ take a level $K_v$ and identify the labels $L_v(b)$
with the quotient of $K_v$ by its intersection with the stabilizer of the
local orbit representative for $b$. On matching tuples assume the
stabilizer lies in $K_v$, has finite index there at the places of a finite
set $Z$, and equals $K_v$ elsewhere. Define `LabelledHits` by
$$
  Y = \coprod_{(c,\lambda)}\prod_{v\in Z} L_v(c_v).
$$

Let $E$ identify a rational group $T$ with all Frobenius fixed points.
Write $T^0$ and $R$ for the inverse images of the degree kernel and
principal subgroup. Suppose $U\le T^0$ maps onto the product level,
$[T^0:RU]$ is finite and $R\cap U$ is finite. Then `rational_mass`
proves that $Y$ and the twisted fixed groupoid are finite, and that the
latter has cardinality
$$
 \frac{\#\ker(A.\mathrm{coinvariantMap})\,[T^0:RU]}{\#(R\cap U)}\ \#Y.
$$
Here each isomorphism class contributes the reciprocal of the order of
its automorphism group.

## Proof

`labelled_mass` uses `tableEquiv` to present the fixed groupoid by the
orbit table of the lift group. The equivalence preserves the cardinality
with constant weight one. The compact cosets of the table form a finite
set. Projecting them to the places in $Z$ by `compactEquiv` and inverting
`hitEquiv` identifies that set with $Y$. The table cardinality formula
therefore gives the class factor for the lifts times $\#Y$.

Transport the compact inclusion, the class index and the unit count along
$E$ to obtain the hypotheses for this formula. The factor comparison
`FixedPresentation.factor_eq_of_map` gives the rational quotient factor,
whose expansion is `FixedPresentation.rational_factor`.
