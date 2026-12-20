# Alternating twisted distributions of an exact resolution

This is the trace calculation for the cohomological form of twisted Aubert duality in AGIKMS §4.1, pp. 80–81. It derives a general formula from additivity of the integrated twisted trace in the Library. The calculation does not require finite-dimensional representations or an involutivity assumption on the degree operators.

## The data

A `TraceDiagram` gives admissible complex representations $C^i$ of one group in degrees $i\geq 0$, intertwining maps $d_i:C^i\to C^{i+1}$ and linear operators $L_i$ commuting with the differentials. The boundary in degree zero is zero. In each positive degree it is the image of the preceding differential. `ExactBelow m` identifies each boundary below $m$ with the corresponding kernel. `Resolves m q` also requires an equivariant surjection $q:C^m\to Y$ with kernel the boundary in degree $m$. No condition on higher degrees enters the calculation.

For a single Haar measure $\mu$, `alternating` evaluates the sum through degree $m$ on a Schwartz–Bruhat test $f$. Suppose $Y$ is admissible and $q L_m=Aq$. Then `alternating_eq` gives

$$
\sum_{i=0}^m (-1)^i \operatorname{tr}(C^i(f)L_i)
= (-1)^m \operatorname{tr}(Y(f)A).
$$

## Derivation

In degree zero the augmentation is an equivalence. The operator identity becomes a conjugacy, so `twistedDistribution_eq_of_equivalent` gives equality of distributions. In the induction step the previous differential maps onto its image. This image is an admissible subrepresentation, and compatibility of the operators gives a well-defined restricted operator there. `resolves_onto` shows that the earlier part resolves this image. The short exact sequence of the image, the last term and the augmentation target gives trace additivity by `twistedDistribution_shortExact`. The two image terms cancel because consecutive degrees have opposite parity. `image_trace` performs the induction for the intermediate images and `alternating_eq` applies the last step to an arbitrary augmentation target.

For a cut complex one must still supply the actual degree representations and operators, admissibility, the indicated exactness and the operator on the final quotient. The formula computes a truncated sum, so higher terms must also be accounted for if using a longer complex.
