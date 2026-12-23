# Endoscopic coefficients of the logarithmic expansion

The definition follows Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, I, II.3.8, pp. 292–294. With compatible Haar measures fixed,
let $L$ represent the elliptic Levi datum $\mathbf M'$ and let $E_i$
represent the ambient elliptic data $\widetilde G'(\tilde s)$ in the sum.
Both are `WeightedTransfer` entries. Their transfer maps on invariant tests
satisfy the regular matching rows. `CoefficientTransfer` records the filters
for the source class and the matching union of classes, the stable rows on
$M'$, and the pullback on germs along the split torus map $\xi$ of matrix
$M$. Its `inj` and `pull` fields and the two root comparisons in
`EndoscopicRow` are the properties in `DiagramRootsStatement` in compatible
split coordinates. Germs use the residue-normalized absolute value on the
same field and a common positive denominator $N$ for the root numerators.

## Transfer on induction quotients

`CoefficientTransfer.fibre` restricts the transpose of Levi transfer to
stable geometric distributions. Nearness of the matching rows and regular
detection imply that transfer carries vanishing tests into vanishing tests.
This gives the support assertion. For restrictions $r,r'_i$ on invariant
tests, `Commutes` requires

$$
 L^*(r f)-r'_i(E_i^* f)\in
 \operatorname{vanishing}(p')+\operatorname{stableKernel}(s).
$$

Here the stars denote transfer of tests. Every stable geometric distribution
on that fibre annihilates the right hand space. Thus if its induction on the
endoscopic side is zero, its transfer pairs to zero with every $r f$.
`CoefficientTransfer.quotient` uses this argument to induce the map from the
stable induction quotient to the ordinary induction quotient on p. 293.

## The sum

For a fixed Levi and lattice class $J$, `rhoEndoscopicJ` is the linear map
on the stable fibre given by the sum on p. 294,

$$
 \rho^{\tilde G,\mathcal E}_J(\mathbf M',\delta)
 = \sum_i i_{\mathbf M'}(\tilde G,\widetilde G'_i)
   \sum_{J'\mapsto J}
   (\xi^*\otimes\operatorname{transfert}_i)\sigma^{G'_i}_{J'}(\delta).
$$

`EndoscopicRow.above` filters the lattice classes by equality of their
integral images with $J$. `term` pulls back the germ and transfers the
quotient factor. `matrixEndoscopicFactor` uses the ratio of the Levi center
index to the ambient center index in II.1.12. Nonelliptic terms have weight
zero and are omitted. The specified finite family must enumerate the
contributing parameters. The stable lifts of the smaller coefficients enter
as `smaller`, with the split coordinates, compatible restrictions and the
root sets supplied for the row. This definition does not construct that
family or prove stability of those smaller coefficients.

For the quasi-split inner case with $\mathbf M'=M$, `rhoIdentityJ` inserts
`StableRow.sigma` directly in the ordinary quotient as the identity term,
then adds the weighted nonidentity terms in common coordinates. This uses
the normalization of II.3.5 (1) with Levi center index one. The definition
makes sense before proving stability of the identity term. The general
comparison with the ordinary coefficient on the transferred input is the
separate proposition of II.3.8.
