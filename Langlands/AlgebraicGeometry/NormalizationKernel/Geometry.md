# Conductor reduction on affine tests

`exists_geometry` supplies the geometric data for the finite-algebra calculation
of the framed normalization kernel in Ngô §5.1. It uses the cover of
`GeometryChart`, the exact sequence of vector spaces $C\to D\to Q\to 0$
there, and the conductor construction of `Conductor`. Here $C$ and $D$ are the
section rings on the affine chart $V$ and its inverse image under $\xi$, and
$Q$ is the global additive defect. Write $I$ for the conductor in $D$,
$B=D/I$ and $A$ for the image of $C$ in $B$.

For an affine test $T$ with ring $R$, `testOpen` is the inverse image of $V$
in $Y_T$ and `upperOpen` its inverse image under $\xi_T$. The former is affine
because the projection to $Y$ is a base change of the affine morphism from
$T$ to $\operatorname{Spec} k$. The latter is also the inverse image of
$\xi^{-1}V$ under the projection to $Z$. Finiteness of $\xi$ makes
$\xi^{-1}V$ affine.

The proof identifies the sections on these two opens with $R\otimes_k C$ and
$R\otimes_k D$. For each rectangle the sections form a pushout of rings over
$\Gamma(\operatorname{Spec} k,\mathcal O)$. Transporting this square along
`Scheme.ΓSpecIso` gives a pushout over $k$. Comparison with the tensor product
pushout gives an equivalence taking $r\otimes a$ to the product of the two
pulled-back functions. Applying this formula to pure tensors and using
additivity proves that $\xi_T$ acts on the curve factor, while a morphism of
affine tests acts on the parameter factor.

`testReduction` takes the inverse of the upstairs equivalence followed by
$R\otimes_k D\to R\otimes_k B$. Transport of `reduces_extended` gives the
`Reduces` property for the actual map on sections. In particular the reduction
is onto, and an upstairs section comes from downstairs exactly when its
reduction belongs to the image of $R\otimes_k A$. The auxiliary ideal in
`Reduces` is unchanged by this transport. Compatibility with changes of test
follows from the parameter formula and `coeff_extend`.

The structure `Geometry` collects these reductions with the open cover, the
isomorphism on $U_T$, injectivity on every open, and the original exact
sequence. `exists_geometry` also gives finite dimensionality of $Q$.
