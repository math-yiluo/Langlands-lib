# The central parameter on a diagonal Cartan direction

`DiagonalCartan j H K` packages a pair of coordinate maps. The ambient complex
Lie algebra $L$ is identified with $Q\times Q$ so that $j$ is diagonal,
and its Cartan $K$ is identified compatibly with $H\times H$. This is an
internal description of the Lie algebra data used for complex groups viewed
as real groups. The results here assume the coordinates and the indicated
split Cartan hypotheses.

Suppose the restriction of an $L$-module to $Q$ is locally finite, with a
`UnitaryForm` whose conjugation stabilizes $H$ and negates the regular
direction $Y$. Suppose the center acts by scalars with Harish-Chandra
parameter $\Lambda$ on $K$. For a highest weight $\mu$ of lowest shifted
coroot norm, set $X=D(\mu)$ as in `CorootNorm`. The theorem
`DiagonalCartan.parameter` gives an element $w$ of the reflection group of
$K$ for which

$$
\operatorname{Re}(w\Lambda)(X,X) = N(\mu).
$$

The proof uses the opposite flag of `VoganLieOpposite`. The diagonal and
anti-diagonal copies of an adjoint weight basis of $Q$ give a symmetric weight
basis of $L$. In particular the complementary list of weights has exactly the
compact weights with their multiplicities. Every nonempty sublist in the
flag shift then represents a nonempty subset of compact roots strictly
negative on $X$. Nonvanishing for the corresponding shifted covariance at
the starting algebra would yield an occurring shifted highest weight up to
Weyl action by `OppositeConditions.weyl_of_not_acyclic`. This contradicts
`IsLowestShifted.no_shift` from `CorootDescent`. The propagation argument of
`VoganLieDescent` therefore gives nonvanishing at the final algebra.

The diagonal element $(X,X)$ acts with real eigenvalues, as follows from
the integral Cartan pairings. Applying `parameter_of_negative` on $K$ to the
final covariance gives a parameter of the same central character. Its real
value is the shifted covariance value plus half the sum of the positive
adjoint eigenvalues. The equality of the two weight lists cancels the two
half sums in `SymmetricWeightBasis.grading_evaluation`, leaving exactly
$\operatorname{Re}\mu(X)$. The equality criterion for highest weight parameter
characters identifies the new parameter with a Weyl translate of $\Lambda$.
