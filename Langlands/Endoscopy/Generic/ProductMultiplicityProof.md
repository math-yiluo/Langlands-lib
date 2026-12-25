# Whittaker forms on a tensor product by restriction to each variable

The module proves `productMultiplicity : ProductMultiplicityStatement`, so
`UnitMultiplicity` passes from two families of complex representations to
the family of their external tensor products indexed by pairs, for the
product subgroup and the character `prodCharacter`.

## Proportionality on one product

The private lemma `external_line` treats one pair of representations
$\pi$ of $G$ and $\sigma$ of $H$ whose Whittaker forms are proportional to
any nonzero one. A Whittaker form $f$ on the product satisfies
$f(\pi(u)a\otimes\sigma(n)b)=\chi(u)\psi(n)f(a\otimes b)$. Taking $n=1$
or $u=1$ shows that each slice of $f$, obtained by fixing one variable, is
a Whittaker form for the other factor.

Let $\Omega$ be a nonzero Whittaker form on the product. Since pure tensors
span, there are $x,y$ with $\Omega(x\otimes y)\ne 0$, so the slices
$b\mapsto\Omega(x\otimes b)$ and $a\mapsto\Omega(a\otimes y)$ are nonzero.
Given another Whittaker form $\ell$, proportionality on the second factor
gives $c$ with $\ell(x\otimes b)=c\,\Omega(x\otimes b)$ for all $b$, so
$\delta=\ell-c\,\Omega$ vanishes on every $x\otimes b$.

Fix $b$. Proportionality on the first factor gives $d$ with
$\delta(a\otimes b)=d\,\Omega(a\otimes y)$ for all $a$. At $a=x$ the left
side vanishes and $\Omega(x\otimes y)\ne 0$, so $d=0$. Hence $\delta$
vanishes on all pure tensors, so $\delta=0$ and $\ell=c\,\Omega$.

## The unique generic pair

By `nontrivial_functionals_external_iff` (module
`Langlands.Endoscopy.Generic.ProductProof`), the product of $\pi_i$ and
$\sigma_j$ has a nonzero Whittaker form exactly when both factors do. The
pair of the two unique generic indices is therefore generic, and any
generic pair has both components generic, hence equal to that pair by the
two uniqueness hypotheses.
