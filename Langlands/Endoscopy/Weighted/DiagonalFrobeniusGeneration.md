# Generation of the decomposition group

For an action of a group $G$ on a commutative ring $N$, write $D_q$ for
the stabilizer of an ideal $q$ and $I_q$ for inertia. `GeneratesModuloInertia`
means that $t\in D_q$ and every $g\in D_q$ has $g(t^j)^{-1}\in I_q$ for
some $j\ge 0$. Equivalently each such $g$ factors as $s t^j$ with
$s\in I_q$. A subgroup contains $D_q$ exactly when it contains $I_q$ and $t$.

Suppose $N$ is integral over a base chart $C$ fixed by the action, $q$ is
maximal and $N/q$ is finite. `IsChartFrob.generates` proves this generation
property whenever $t$ is an arithmetic Frobenius lift over $C$. Indeed the
residue action `Ideal.Quotient.stabilizerHom` has inertia as its kernel.
On $N/q$, the congruence in `IsChartFrob` gives exactly arithmetic Frobenius
over $C/(q\cap C)$. By `arithmetic_generates` of
`Langlands.Galois.FiniteField.ComparisonProof`, every automorphism of this
finite field extension is a nonnegative power of this Frobenius. Applying
this to the image of $g$ proves the desired kernel membership.

`FiniteLift.frob_generates` applies the argument to the normalization of
the first chart. Finiteness follows from the finite separable extension
of the cover function field and finiteness over the quotient. The base is
fixed by `baseAction_chart` and the deck action. In particular the choice
`chartFrob` of `DiagonalLiftFrobenius` generates modulo inertia.
