# Uniqueness from the first derived inverse-limit comparison

`canonicalClassUniquenessReduction` proves the uniqueness implication in
T. Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations* (2018), Proposition 3.5.2, **conditional on**
`LimOneInjectivityStatement`. It does not prove the arithmetic injectivity
assertion or the existence of a class.

The proof uses the more general joint injectivity theorem
`BandH2.eq_of_finiteImage_eq_of_adelicImage_eq`. Let $c,d$ be continuous global
factor sets representing two classes with equal finite images and equal adelic
images. The equality of the finite images gives continuous comparison cochains
$b_n$ at each stage. These need not be compatible. Write $D$ for the transition
from stage $n+1$ to $n$. Both $D b_{n+1}$ and $b_n$ compare the same pair of
factor sets, so their ratio $\delta_n=D b_{n+1}/b_n$ is a crossed homomorphism.

Equality of the adelic images in `AdelicComplex.H2` gives a *compatible*
family $(t_n,u_n)$ of comparing cochains. With $j$ the principal embedding
on points, the pair $E_n=(t_n/j(b_n),u_n)$ is a degree-one adelic
hypercocycle. Compatibility of $(t_n,u_n)$ gives
$E_n=(j(\delta_n),1)D E_{n+1}$. Apply `LimOneInjectivityStatement` to obtain
crossed homomorphisms $z_n$ and points $p_n$ with
\[
\delta_n(\sigma)\,\sigma p_n
   = \frac{z_n(\sigma)}{D z_{n+1}(\sigma)}\,p_n.
\]
By surjectivity on finite geometric points, one can choose $q_n$ recursively
with $D q_{n+1}=q_np_n$. The adjusted cochains
$b'_n(\sigma)=b_n(\sigma)z_n(\sigma)(\sigma q_n/q_n)$ still compare the two
factor sets because the factor multiplying $b_n$ is a crossed homomorphism.
The displayed relation now gives $D b'_{n+1}=b'_n$ on cochains, not just on
classes. `BandCocycle.toClass_eq_of_stepChange` assembles these cochains through
the topological isomorphism `Tower.restrict`, yielding a single continuous
comparison of $c$ and $d$.

For two canonical classes, the finite equality comes from
`BandH2.FiniteCondition.finiteImage_eq`. The adelic equalities are compared
using the local extension uniqueness theorem `canonicalExtensionUniqueness`
and `BandH2.AdelicCondition.eq_adelic`. In particular, equality at every
finite adelic level alone is not substituted for equality in the inverse-limit
adelic quotient.
