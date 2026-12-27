# Descent of the endoscopic expansion to the original Levi

`EndoscopicGermExpansionStatement` concerns a source Levi $M$ of $X$ over a nonarchimedean local field of characteristic zero. Write $D,U$ for the two germ centres, $J$ for the endoscopic integral `C.E.integral C.stable`, and $T$ for the sum of dual Levi transfers on tuples $d$ of stable geometric distributions. For each elliptic Levi datum $i$, assume `TargetGermCharts` for the extensions of the stable target rows and `ProperGermFibres` for the given intermediate terms $m$. These hypotheses are detailed in `IndividualGermExpansion`.

## Lifting hypothesis

Let $N$ be the filter `D.near (equisingularSupport L)`. The condition `LocalGermLifts` on the tuple filter $B$ and individual filters $K_i$ says that

* for every $B$-large set $S$, the image $T(S)$ is $N$-large, and
* each coordinate, viewed as a distribution, tends along $B$ to $K_i$.

The first property is expressed as $N\leq\operatorname{map}(T,B)$. It applies to arbitrarily small allowed sets of lifts. Neither a choice of linear section nor a uniform choice of neighbourhood for all test functions is required.

## Conclusions

Put $P=J\circ D.\mathrm{ordinary}+\mathrm{endoscopicMiddle}(m)$ and let $g$ be the Shalika projection of $J-P$ to the local dual at $U.c$. Then $g$ is supported there, and for each test class $f$ we have eventually along $N$

$$ J(\gamma)(f)=g(\gamma)(f)+P(\gamma)(f). $$

For $B$-almost all tuples (in the sense of filters), the sum of the individual top terms evaluated at their coordinates equals $g(Td)$ **as a distribution**. Each individual top term is the `endoscopicWeighted` sum of dual transfers of $h_{ij}$ with the matrix centre index coefficients. On one $B$-large set this sum agrees for any two decompositions of the same input. Any other supported expansion with the same $J$ and $P$ has top term equal to $g$ as a germ along $N$.

## Origin and scope

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.6 (5)–(7), pp. 269–270, decompose the source distribution, add the individual top terms and deduce independence by removing the proper terms. The filter formulation uses the given descent of the weighted integral in `ComparisonInputs` and the common proper rows provided by the fibre hypotheses. In the ordinary specialization this gives the endoscopic side of Arthur, *A stable trace formula III*, §3, (3.3), p. 30, conditional on those inputs. The assertion does not establish local lifting, the geometric identities on proper fibres, the stable target expansions or equality with the invariant germ.
