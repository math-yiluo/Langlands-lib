# First-variable shifts of the derived cohomology product

The degree-lowering maps in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§7.4.6–7.4.9, motivate comparing a class in degree $-1$ with a
morphism out of the shifted tensor unit. The relevant compatibility of the
derived product with shifts holds for any two derived objects $A,B$ in the
abelian monoidal setting of `CapDerived.product`.

`CapDerived.shiftTensor` is the canonical map
$A[a]\otimes B\to(A\otimes B)[a]$ of the derived tensor product. For
$i+j=n$, `CapDerived.product_shift` asserts equality of two maps from
$H^i(A[a])\otimes H^j(B)$ to $H^{a+n}(A\otimes B)$. One takes the
product first and then uses `shiftTensor` and the cohomology shift
isomorphism. The other uses the shift isomorphism on the first input and
then takes the product in degrees $a+i,j$.

The proof uses `CapDerived.ext` to test both maps against cochain models
$P,K$. Naturality of `shiftTensor` and the first-variable identity in
`DerivedCategory.nativeDerivedClosedTensorShifts` move the shift through
the comparison from derived to ordinary tensor. Thus the shifted product
can be evaluated on $P[a],K$. The identity
`DerivedCategory.shiftMap_homologyFunctor_map_Q` transports the shift on
cohomology through localization. In these coordinates the required
compatibility on representatives is `CapCycles.product_shift`. Applying
the same localization formula to the identity of $P[a]$ identifies the
shift isomorphism on the first input, which finishes the comparison.
