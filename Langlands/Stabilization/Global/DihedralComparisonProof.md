# The dihedral comparison on a single tuple

`dihedralComparison` proves `DihedralComparisonStatement`. It first
compares the class expansions at a quasisplit site. The same expansions
then work for every separating product at the prescribed level.

## The class identity

Fix a nonnegative radius and assume the inputs of the ordinary Hecke
diagram. Write $I$ for the invariant class expansion given by
`invariant_expands`. The subtraction identity and the stable reductions
come from `heckeProper`. Apply `HeckeStage.stableExpansion_of_reduction`
to the quasisplit residual to obtain its level and class expansions
$V,W$. Use `lower_expands` to choose the corresponding expansions $U,T$
on all proper targets.

Subtract the residual expansion from the invariant one at both the level
and class stages. Applied to the level difference, `heckeComparison`
supplies a class expansion satisfying the endoscopic identity.
By uniqueness in `heckeDescent`, this expansion equals $I-W$. Evaluating
the comparison on $U,T$ gives `ClassIdentity id (I - W) T`. For the
specified split dihedral datum $e$, `sl2Coefficient` and the coefficient
identification in `Pair` give $1/4$ independently of the tuple.

## Isolating a tuple

Assume `SoleFibre` at a level $S$ containing the exceptional places, and
`Separates` for the local tests. For a tuple $a$, choose a test at each
selected place $v$ with trace one on $a_v$ and zero on the other labels.
The product trace is one on $a$. On any distinct tuple a differing coordinate
contributes a zero factor. Since the twist is ordinary, it preserves the
outside subgroup, so `jointTensor` places the product at the required
level. `HeckeSystem.exists_levelMatching` gives matches at every datum.
`SoleFibre` implies the two-class support condition on these tests by
interpreting membership in the support as nonvanishing of a coefficient.

Keep the local representations and signs and replace the original test by
this product. Write $x,y$ for the values of $I,W$ at the source class on this
product, $t$ for the sum of the two torus class values of $T$ on the
match at $e$, and $s(a)$ for the product of local signs. Applying
`dihedralClass` to the new `PacketTest` gives

$$
 x-y=\frac{t}{4},\qquad m_{LL}(a)=\frac{1+s(a)}{2}.
$$

Here $m_{LL}$ is the type (a) multiplicity `PacketTest.multiplicity`,
with natural numbers cast into $\mathbb C$ in these formulas.
Subtracting yields

$$
 x-m_{LL}(a)=\left(y-\frac12\right)+\frac{t-2s(a)}4.
$$

For any $m$ satisfying `Presents`, the product trace reduces the
invariant sum to its $a$-term, so $x=m(a)$ in $\mathbb C$. If in
addition $t=2s(a)$, the error is exactly $y-1/2$. Injectivity of the
natural-number cast into $\mathbb C$ then gives $m(a)=m_{LL}(a)$ if
and only if $y=1/2$. The construction of the isolating product and the
error identity require neither a presentation by $m$ nor the equality
$t=2s(a)$.
