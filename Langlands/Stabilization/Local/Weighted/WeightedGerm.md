# Extracting a weighted germ from the lower Levi terms

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.3 (pp. 262–263) and II.2.6 (pp. 267–268) specify weighted germs by a sum over Levi spaces. The maximal term in each sum is evaluated by the ordinary pairing. The definitions here extract its coefficient as an element of the local dual.

In measure coordinates, `Dist A` represents the source dual containing $D_{\mathrm{géom}}(\tilde M(F),\omega)\otimes\mathrm{Mes}(M(F))^*$ and `B.Q` represents the invariant tests $I(\tilde G(F),\omega)\otimes\mathrm{Mes}(G(F))$. The choices of measures are held fixed. The parameter map on the source records semisimple support. Given the central set of parameters and the set `E` of equisingular parameters, `equisingularNear` restricts the proximity filter to the distributions supported on `E`. One can further restrict this filter, for example to stable distributions.

Let $I$ denote the weighted integral in dual coordinates. `properLeviTerms` forms the linear map

$$P=\sum_{L\ne G} J_L\circ h_L,$$

where the finite index runs over the proper Levi spaces containing $M$, $h_L$ represents the germ from $M$ to $L$, and $J_L$ evaluates the corresponding weighted integral from $L$ to $G$. The intermediate test spaces may vary with $L$. These linear maps may be extended to the ambient dual when originally defined only on a subspace. The germ uses only their values near the given support.

For target parameters `C`, denote by $N$ the tests whose regular evaluations vanish near `C`. `WeightedLocality` asks that for each $f\in N$, $I(\gamma)(f)=P(\gamma)(f)$ sufficiently near the source center. `weightedProjection` composes $I-P$ with the transposed splitting of `Germs` for the target. Its class in the source filter is `weightedShalika`. `WeightedExpansion` requires a representative $g$ with range supported on `C` and, for each test $f$,

$$I(\gamma)(f)=g(\gamma)(f)+P(\gamma)(f)$$

for all sufficiently close $\gamma$. The definitions treat the weighted integrals and the lower terms as inputs. They apply to each choice of the system of functions $B$ by taking the corresponding integrals and lower germs.
