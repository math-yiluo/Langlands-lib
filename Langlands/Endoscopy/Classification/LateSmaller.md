# Stable terms on a proper product

Arthur, *The Endoscopic Classification of Representations*, Corollary
4.1.3 and the following remark (p. 170), uses the stable formula in
strictly smaller degree on the two simple factors of a proper product.
This is the induction step for the proper data in (7.4.7), p. 418.
Compare Mok, *Endoscopic classification of representations of quasi-split
unitary groups*, §8.4, (8.4.1)–(8.4.2), p. 238.

`LateSmallerStatement` carries this out at one test of the product,
conditional on the factorization and lift data described below. It uses
`HeckeLower` with the same ranks and label changes as in the preliminary
[Hecke induction](../../Stabilization/Global/HeckeInduction.md).

## Cutting down the class sum

`Late.ProductFibre` records the data at the specified class and test of a
factorization of the form `HeckeParameter.Factors` in
[HeckeSimpleForms](../../Stabilization/Global/HeckeSimpleForms.md).
For each index $i$ there are lower classes $L_i,M_i$ of complementary
degrees, both strictly below $N$, and a tensor of symmetric tests $z_i$.
The class rules `reads` are addition of the archimedean multisets and
multiplication of the finite polynomials after the embedding twists.
`term` is the evaluation of the actual stable pairing on $z_i$.

Assume `HeckeRanks.Below`, class separation and injectivity, and let the
ambient parameter $\psi$ be elliptic. Any nonzero term must satisfy
`Fits`, so there are transported parameters $s,r$ in the two lower
classes with $\psi=s+r$. This assertion uses no finiteness of the index
set and requires no lower stable multiplicity formula.

## Applying the smaller formulas

`Dictionary` supplies a finite set of indices consisting exactly of
those satisfying `Fits`. At each such index it supplies finite lift sets
for the lower classes. `LowerTerms.Formula` is the induction hypothesis
on each lower class when realized by a transported elliptic parameter.
The stable value on a symmetric test $f$ is

$$\sum_a |S_a|^{-1}\epsilon_a T_a(f).$$

The transfers $T_a$ are linear forms. The pairs of lifts over the selected
indices are in bijection with the lifts $p$ on the product. Under this
bijection the orders and signs multiply, and $T_p$ is the tensor pairing
of the two transfers at $z_i$. Thus the expression applies also to tests
which are sums of pure tensors. For any `HasSum` of the original series
with value $V$, the theorem concludes

$$V=\sum_p |S_p|^{-1}\epsilon_p T_p.$$

For the proper contributions in the restricted comparison, $V$ is the
Hecke contribution at the matching test before multiplication by $\iota$.
One must supply its tensor decomposition with the indicated `HasSum`,
the finite incidence and sign and value identifications and the stable
formulas in smaller degree. The factorization hypothesis by itself does
not choose a decomposition equipped with such a dictionary.
