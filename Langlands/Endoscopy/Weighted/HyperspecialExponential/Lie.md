# The bracket criterion for a topologically nilpotent tangent

Consider a reductive integral model of an affine group over a characteristic-zero
nonarchimedean local field satisfying `WaldspurgerGroupBound`.
`mem_hyperspecialLattice_iff` proves that a topologically nilpotent tangent $X$
is in the model's Lie lattice if and only if $[X,Y]$ belongs to this lattice
for every lattice vector $Y$. This is the Lie algebra step in the integral
criterion for the exponential. It uses the Library's smooth Lie lattice and
reduction theorems, together with the following argument.

Choose a monomorphic representation of the model. The forward implication is
bracket compatibility of the model tangent map from `LieFibre`. For the
converse, the zero vector already lies in the lattice. Otherwise `LieBound`
ensures that two is nonzero in the geometric residue field.

Choose a uniformizer $\pi$. By `LieDivision` some $\pi^m X$ belongs to the
lattice. We show inductively that this implies integrality of $X$. For a
positive exponent set $r=\pi^m$ and let $x$ be the model tangent mapping to
$rX$. The bracket hypothesis, compatibility and injectivity show that each
$[x,y]$ is a multiple of $r$ in the model Lie module. Hence all these brackets
vanish over the geometric residue field. Meanwhile the matrix of $x$ over the
local field is $r$ times the matrix of $X$ in the generic representation.
Topological nilpotence and `nilpotent_of_tendsto` make the reduced matrix of
$x$ nilpotent. Thus `fibre_zero` shows that this matrix vanishes.

By `divisible_of_matrix_zero`, $x$ is divisible by $\pi$ in the model Lie
module. Cancelling $\pi$ over the field lowers the exponent by one, so the
induction reaches $X$ itself.
