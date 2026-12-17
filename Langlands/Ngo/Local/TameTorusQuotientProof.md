# Determining the cocharacter class from an equivariant torus point

`tameQuotient` proves `TameQuotientStatement` from the module
`Langlands.Ngo.Local.TameTorusQuotient`. It constructs the quotient
homomorphism using the relation `tameRepresents`. As in that module, write
$n$ for the degree of $L/K((t))$, $N=\sum_{i=0}^{n-1}s^i$ (`cyclicSum`) and
$W=-\sum_{i=0}^{n-1}i s^i$ (`cyclicWeight`).

First, `cyclic_coinvariant_relations` shows that the submodule of
coinvariant relations equals the image of $\rho(g)-1$. Indeed each action
operator is a nonnegative power of $\rho(g)$, so the geometric sum
expresses its difference from the identity in this image. The reverse
inclusion is immediate. Under the pairing, the same relations have the
form $d\circ(s-1)$. For a relation $\rho(g)b-b$ take $d$ to be the
negative of the functional of $\rho(g)b$. In the reverse direction use
$\rho(g^{-1})b-b$ with $b$ corresponding to $d$.

Take the orders and leading coefficients of the character values of $p$.
`tame_rotation` makes these two homomorphisms an equivariant pair.
`cyclic_leading_surjective` then gives a cocharacter representing $p$
(`exists_tameRepresents`). Applying `cyclic_leading_ker` to the difference
of two functionals shows that another cocharacter represents the same
point precisely when it has the same class in the coinvariants
(`tameRepresents_iff`).

Choose a representative for each point and take its coinvariant class.
The identity is represented by zero and products are represented by sums
(`tameRepresents.mul`), so independence of the chosen representative gives
a homomorphism. For any cocharacter $y$, `tameMonomial` has values
$u^{\langle y,Nx\rangle}\zeta^{\langle y,Wx\rangle}$, where $u$ is the
parameter `tameParameter c` and $\zeta$ is viewed in $L$ through
`tameConstant`. The operator identities of `cyclic_leading_act`, the
rotation of the parameter and the invariance of constants give
equivariance (`tameMonomial_mem`). Its orders and leading coefficients
realize the required class (`tameMonomial_represents`), proving
surjectivity.

The zero class condition becomes `tameNeutral` by `tameOrder_one_iff`,
the identification of integral leading coefficients with residues in
`tame_integral_spec`, and `cyclicSum_zero_iff` on characters
(`tameRepresents_zero_iff`). Finally the formula on representatives
forces the value of every homomorphism satisfying the statement at every
point, which proves uniqueness.
