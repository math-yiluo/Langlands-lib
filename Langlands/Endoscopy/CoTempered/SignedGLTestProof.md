# Rank-one tests for the signed GL factors

`signedGLTest` proves `SignedGLTestStatement`. The construction works in
the given irreducible admissible models of the block representations.

## An invariant projection on each occurring block

The lift of the identity permutation with all signs negative acts by the
block automorphisms. Restricting its continuous action to a coordinate
axis and projecting back gives continuity of each occurring $\theta$.
Such an involution preserves the Haar measure, by
`RankinSelberg.measurePreserving_involutive_automorphism`.

Choose $x\ne0$ and the eigenvector $v=Tx+x$ if it is nonzero. Otherwise
use $v=x$. Thus $Tv=zv$ with $z^2=1$. Choose a compact open subgroup $K$
fixing $v$. On the finite-dimensional fixed space choose a functional
$\varphi$ taking $v$ to $1$. The fixed space is simple for the Hecke
corner. By `RankOneGraded.exists_forall_eq_smul_of_isSimpleModule`, an
element of the corner acts there by $y\mapsto\varphi(y)v$. Multiplication
on the right by the normalized indicator of $K$ gives a test whose action
on the full space is $P(y)=\ell(y)v$, where $\ell$ is $\varphi$ composed
with the fixed-vector projection.

Pulling the test back by $\theta$ changes its action to $TPT$, by the
change of variables in the integrated action and the intertwining law.
Averaging the two tests gives an invariant test. Its functional is
$\ell'=(\ell+z\ell\circ T)/2$ with $\ell'(v)=1$, so the new operator is
still a projection onto the same line. Every positive convolution power
acts by that projection. The finite-rank trace after composition on the
right with $T^e$ is $\ell'(T^e v)$, equal to the required sign.

## The tensor and the cycles

Make the choices by label, using zero data on labels absent from the
presentation. By `BaseChange.integratedAction_external_tprod` the tensor
test acts by projection onto the tensor of the vectors $v$. Its
functional is the product of the individual functionals on pure tensors,
which takes value $1$ on the chosen tensor. In `SignedTensor.action_tprod`
each inverse permutation moves a vector between copies of the same label.
The twist in each destination therefore multiplies that vector by the
corresponding sign. The product of the signs is the eigenvalue of the
whole tensor, hence the finite-rank twisted trace. All factors are nonzero.

Reindex this product by the row and position equivalence `C.pos`. All
positions of a row carry the label of its first position, and within a
row the sign is a character of $\mathbf Z/2$ since $z^2=1$. Its value on
the sum of the flips is therefore the product of the signs of the row,
and by the single-block computation above it equals the convolution
trace of that row. The argument is uniform: for a presentation without
positions both products are empty and equal to $1$.
