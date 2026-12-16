# Extension of scalars for commutative algebras

For a commutative ring $R$ (an object of `CommRingCat`) and a commutative
$R$-algebra $K$, `Langlands.CommAlgCat.extendScalars R K` is the functor from
commutative $R$-algebras to commutative $K$-algebras sending $A$ to
$K \otimes_R A$, with its $K$-algebra structure from the left factor. A map of
$R$-algebras $f : A \to B$ goes to $\mathrm{id}_K \otimes f$. The two
`simp` lemmas record the underlying type of the image of $A$ and the value
of the image of $f$ on pure tensors.

It is left adjoint to `Langlands.GroupScheme.SmoothNormalizer.res`, which
regards a $K$-algebra as an $R$-algebra; this file does not state or prove
the adjunction.

## Provenance

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.1, p. 39, works with the ring of integers $\mathcal O_v$ of a local
field of equal characteristic whose residue field $k_v$ is a finite
extension of the finite field $k$. For an affine $k$-scheme
$\operatorname{Spec} R$ he forms $X_v \hat\times S =
\operatorname{Spec}(\mathcal O_v \hat\otimes_k R)$, the $v$-adic completion of
$\mathcal O_v \otimes_k R$. With a uniformizer $t$ chosen as on p. 39,
$\mathcal O_v = k_v[[t]]$ and the completion is
$\varprojlim_n (k_v[t]/t^n) \otimes_k R = (k_v \otimes_k R)[[t]]$. So Ngô's
functors on $k$-algebras are the composites of `extendScalars k k_v` with the
corresponding functors on $k_v$-algebras defined through $A[[t]]$. The
functor itself is the standard extension of scalars.
