# Contracting an eigenvector of an inner derivation

`GradedNilpotent.eigenvectorContraction` proves
[`EigenvectorContractionStatement`](AssociatedExponential.md). Let $K$ be
algebraically closed of characteristic $p>3$ and let $H$ be an affine
connected reductive group scheme over $K$. Suppose `WaldspurgerGood N p`
holds and the split rank of $H$ is at most $N$. If $D,X$ in the Lie
algebra of $H$ satisfy $[D,X]=2X$, then some cocharacter of $H$ has $X$
in its strictly positive Lie part. The argument includes $X=0$.

## Reduction to torus weights

`Lie.exists_isSemisimpleElement_primePowerKernel` gives an exponent $r$
such that the Lie prime power $Z$ of $D$ for $p^r$ is semisimple.
In finite tangent coordinates `Lie.adjointDifferentialLieHom_apply_bracket`
identifies the differential of the adjoint representation with the bracket.
By `Lie.adjointDifferentialFamily_primePowerKernel`, the operator for $Z$
is the $p^r$-th power of the operator for $D$. Thus `prime_power_eigenvalue`
gives $[Z,X]=bX$ with $b=2^{p^r}$. We only need $b\ne 0$, which follows
from $p>3$.

Apply `Lie.exists_isMaximalTorus_forall_tangent_of_pairwise` to the singleton
list containing $Z$. It gives a maximal torus $i:T\to H$ and a tangent
vector $Y$ of $T$ with $di(Y)=Z$. This torus splits over $K$. Write
$v(\chi)=d\chi(Y)$ for `LocalExp.tangentValue Y`, an additive map from
the character lattice to $K$.

In `mem_positive_of_toral`, decompose $X=\sum_\chi X_\chi$ in the direct
sum of algebraic weight spaces for $T$. By
`Lie.adjointDifferentialFamily_targetMap_of_mem_weightSpace` and the
bracket comparison, $[Z,X_\chi]=v(\chi)X_\chi$. Uniqueness of components
implies $v(\chi)=b$ for each nonzero component. Since $v(0)=0$, each such
character is nonzero and hence a root. This argument allows different
characters to have the same differential.

## One coweight for the entire fibre

`EigenvectorContraction.exists_positive_coweight` derives a lattice
criterion directly from the two rational tests in [GoodPrime](GoodPrime.md).
It applies to a finite root datum with a character lattice identified with
$\mathbb Z^n$, $n\le N$, and any additive map $v$ from that lattice to $K$.
Transport the datum to finite coordinates using the perfect pairing for
the coweight lattice. For a root $\alpha_j$, write
$u_j=(\langle\alpha_j,\alpha_k^\vee\rangle)_k$ for `corootValues`.

Choose a linearly independent spanning subfamily $u_{i(t)}$ of the rows
with $v(\alpha_j)=b$. For a row in this family or its original fibre, write
$u_j=\sum_t c_t u_{i(t)}$ over $\mathbb Q$. The saturation test applies
because $u_j$ has integral entries. Thus $d=\prod_t\operatorname{den}(c_t)$
is prime to $p$. Put $z_t=d c_t\in\mathbb Z$. The difference
$$
\sum_t z_t\alpha_{i(t)}-d\alpha_j
$$
pairs to zero with every coroot. It lies in the root span, so anisotropy
of the root form makes it zero (`integral_relation`). Applying $v$ and
cancelling $b$ shows that $d-\sum_t z_t$ vanishes in $K$. The affine test
says that $1-\sum_t c_t$ is zero or a $p$-unit. The latter would have
numerator prime to $p$, impossible since its multiple by $d$ is an integer
vanishing in $K$. This proves `sum_eq_one`.

Define a rational linear functional taking value one on the chosen basis,
and extend it to the full row space. By the coefficient sum just proved,
it takes value one on every row in the fibre (`unit_on_fibre`). Multiply
its standard coordinates by a common positive denominator $d'$ to get
integers $a_k$. Then $y=\sum_k a_k\alpha_k^\vee$ pairs with each root in
the fibre to give $d'>0$. Transport this coweight back to the original
datum.

For `positive_on_roots`, `rootDatumExistence` supplies the datum of $T$.
A splitting identifies the character lattice with $\mathbb Z^n$ and
`IsSplitSubtorus.card_le_splitRank` gives $n\le N$. Apply the criterion to
$v$ and $b$ above. The resulting cocharacter $y$ of $T$ has positive
pairing with every character supporting $X$. Finally,
`cocharacterPositiveLie_eq_iSup_succ` and
`iSup_nat_succ_weightSpace_cocharacter` identify the positive Lie part of
$i\circ y$ with the sum of the weight spaces with positive pairing.
It contains $X$ by closure under finite sums.
