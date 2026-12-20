# The operator on the GL quotient

`ArthurComparisonStatement` states the nonarchimedean comparison of AGIKMS,
Theorem 1.9.1 (p. 28), for the ordered strings of §3.3, in the image
realization of the row quotients. The hypothesis `HasTemperedComparison`
is the zero-parameter input for this rank, character and self-dual measure.
The deduction in the paper uses the tempered case (pp. 65–66) and the
standard module diagram (pp. 70–71).

Take the strings, discrete series and a permutation $\sigma$ matching the
opposite weights. The permutation goes from the pinned Levi to the
original Levi, in the direction $W(\theta(M),M)$. As in
`MainDiagramStatement`, the assertion supplies the regular row families,
the unique reordering value, the refined permutation $\rho$ with its Weyl
identity and the matched inducing data. For each such realization the map
$d$ is `langlandsProjection`, a standard projection. The source is the
induction in decreasing order of the weights. The target is the induction
of the images of the normalized row operators.

`ArthurDiagram` includes `TwistedDiagram`, so a given family of block
identifications has a unique descent $b$ along the row projections, and
the actual horizontal operators $U,V$ exist uniquely and satisfy
$dU=Vd$. The block identifications themselves are input. For the
comparison `ArthurOperators` requires the common inducing tensor to be
Whittaker-normalized in the upper order (`IsLeviNormalized`). This is the
normalization of Lemma 3.4.1(2) used to identify the maps in the two
orders on p. 72. The lower identification here is specified by descent
of those maps. This statement does not construct the block equivalences
from an abstract parameter or compare two independently chosen Levi
normalizations.

Under that normalization $U$ is the unique Whittaker twist operator on
the standard module. For **every** choice of normalized twist $T$ there,
$V$ satisfies `IsArthurDescent` and

$$
            V=A \qquad\text{for every Arthur descent }A\text{ of }T.
$$

In particular $V$ is an involution with the pinned covariance and
$V(rf)=r(Tf)$ for every intertwining map $r$ to the quotient and every
section $f$. This is the characterization of Arthur's extension in §1.4,
pp. 18–19. The reason the single diagram suffices is that $d$ is
surjective and spans the maps to the quotient. The statement keeps the
comparison at zero explicit and assumes no commutation of the diagram.
