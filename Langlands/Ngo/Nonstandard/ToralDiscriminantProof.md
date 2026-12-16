# The scalar unit in the discriminant comparison

`Langlands.Ngo.Nonstandard.toralDiscriminant` proves
[`ToralDiscriminantStatement`](ToralComparison.md). Let $R$ be a commutative
ring in which $2$ and both [lattice indices](CharacterLattices.md) are units.
Take $R$-algebra isomorphisms $t:P_B\to P_A$ of the toral algebras and
$c:C_B\to C_A$ of their Weyl invariant subalgebras. Assume `IdentifiesLinear`
for $t$ and `RestrictsToInvariants` for $t,c$. We construct a unit
$s\in R^\times$ such that the [products of root forms](../ToralQuotient.md)
satisfy $c(\Delta_B)=s\Delta_A$.

## One root

Write $f=\psi^*$ for rational character pullback from $B$ to $A$ and view
$L_1=X_A$ and $L_2=fX_B$ inside the rational character space of $A$. Set
$m_i=[L_i:L_1\cap L_2]$. By [`rootScaling`](RootScalingProof.md) there is
a bijection $\sigma:I_B\to I_A$ and for each $j$ a positive rational $q$
with $f(\beta_j)=q\alpha_{\sigma(j)}$. Write $q=a/b$ in lowest terms with
$a,b$ positive. Positivity identifies the natural absolute value of the
numerator used in `RootScaleBounds` with the numerator itself.

In `rootLinear_unit`, `AddSubgroup.nsmul_relIndex_mem` puts $m_2 f(\beta_j)$
in $L_1$ and $m_1\alpha_{\sigma(j)}$ in $L_2$. Applying $f^{-1}$ to the
second inclusion gives $m_1 f^{-1}(\alpha_{\sigma(j)})\in X_B$. Thus the
two implications of `RootScaleBounds` yield
$$
 b\mid 2m_2,\qquad a\mid 2m_1.
$$
Both divisibilities persist in $R$. Since every divisor of a unit in a
commutative ring is a unit, the images $b_R,a_R$ belong to $R^\times$.

Clearing $b$ in the rational character space gives the integral pair
$f(b\beta_j)=a\alpha_{\sigma(j)}$. Let $\ell$ denote `toralLinear`.
The map $x\mapsto 1\otimes x$ followed by the inclusion of generators in
the symmetric algebra is additive. Hence `toralLinear_nsmul` gives
$\ell(nx)=n_R\ell(x)$ for every natural $n$. Apply `IdentifiesLinear` to
the integral pair and use $R$-linearity of $t$ to obtain
$$
 b_R\,t(\ell_B(\beta_j))=a_R\,\ell_A(\alpha_{\sigma(j)}).
$$
Cancelling $b_R$ gives the factor $s_j=b_R^{-1}a_R$ without requiring a
map $\mathbb Q\to R$.

## All signed roots

Check equality in the ambient toral algebra. `RestrictsToInvariants` lets
us apply $t$ to the product supplied by `rootDiscriminant_val`. Extract
the scalars by `Finset.prod_smul` and reindex by `Equiv.prod_comp` to get
$$
 c(\Delta_B)=\prod_{j\in I_B} t(\ell_B(\beta_j))
 =\left(\prod_{j\in I_B}s_j\right)\prod_{i\in I_A}\ell_A(\alpha_i)
 =\left(\prod_{j\in I_B}s_j\right)\Delta_A.
$$
The product of the scalars is taken in $R^\times$. Both signs of every root occur,
and for empty root systems the unit and both discriminants are $1$.
