# Pinned separation on the split general linear group

`PinnedSeparationStatement` specializes the discrete coefficient of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1205–1206, to $GL_n$ over a number field, $n>0$,
with the alternating signed antidiagonal twist and trivial characters.
For $n=2$ this uses the pinned involution $g\mapsto J\,{}^tg^{-1}J^{-1}$.
It applies in particular to invariant pairs with hyperspecial unit
factors outside the retained places. The statement allows an arbitrary
set of pairs with matching level, as the comparison does not require
invariance of individual labels.

On the canonical quotient let $U$ be `Pinned.twist`, the unitary pullback.
For a restricted tensor $f$, put $k=f/2$. For each image label $j$ let
$S_j$ denote `levelSelectedParts` at its infinitesimal and away Hecke
characters. The coefficient $I_j(0,f)$ equals `Operators.trace` of the
normalized `piDisc` at zero. `DiscreteTermSeparation` identifies it with
$$
  \operatorname{tr}\left(\left.\operatorname{pr}_{S_j}\,R(k) U
                        \right|_{S_j}\right)
    +\sum_{i=(M,u)} a_i\operatorname{tr}(X_{j,i}(k)),
$$
where $R(k)$ integrates the canonical right action against full Haar
measure, $a_i$ is `LeviDatum.coefficient`, and $X_{j,i}(k)$ is the
proper `fibreOp` on the selected induced space. Both kinds of compression
are trace class. The proper sum equals `mwSum` at zero with the ambient
transfer and standard operators built at a distinguished image label.
The common factor $1/2$ occurs once in each test. The sum of the
coefficients over the pairs at each imaginary radius converges absolutely
to `atRadius` for the chosen label set.

This assertion assumes `LeviHeightActionStatement`. It supplies the
remaining `ProperInputs` using `inducedRealization`, `inducedTransfer`
and `standardTerms`. The comparison takes a `ProperFamily`, finiteness of
its index types, an archimedean Cartan frame and `CountedDiscreteSpectrum`
for the canonical and induced actions as inputs. It does not construct
those data or prove that a given set of pairs exhausts the full expansion.
