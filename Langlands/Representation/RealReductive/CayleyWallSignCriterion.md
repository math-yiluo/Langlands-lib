# The central sign and integrality on a single Cayley wall

Let $k$ be the compact inverse Cayley Cartan, $b$ its distinguished root,
$N$ the corresponding coroot generator, and $T$ the tangent inclusion.
Let $M$ be the norm-one Levi of the parabolic pair and $c$ its central
coroot element. For a parameter $\lambda$ put $S$ equal to its strictly
positive roots and $W=$ `wallResidualWeight`$(S,b,\lambda)$.
`HasWallResidualSign` asks for a nonzero vector in the inducing series on
which $c$ acts by $\exp W(\pi N)$. This definition takes the sign from the
compact residual character factor of `CompactResidualWeight`.

## Periods and tangent exponentials

`exists_wallLogarithm_of_period` applies analytic integrality of the root
$b$ to a period $X$. Since $b(Tz+rN)=2ir$, one obtains
$X=Tz+n\pi N$ for some integer $n$. Then $m=\exp(Tz)$ in the Levi satisfies
$mc^n=1$ by `exp_wallLogarithm`, so $m$ is central.

`isAnalyticallyIntegral_of_wallLeviAction` applies to any form $W$ for which
$c$ acts by the indicated scalar on the whole representation and the central
tangent exponentials act by $\exp W(Tz)$ on a fixed nonzero vector. The
square of the scalar is one because $c^2=1$. The action of $mc^n$ now gives
$\exp W(X)=1$. The period criterion from `AdjointSpinRhoProof` proves
analytic integrality.

## Application to a discrete series

Assume that the ambient group is connected and that $\lambda$ is singular
precisely at $\pm b$. Its restriction to the Levi is the parameter of an
embedded connected discrete series. In `wallLeviExponential_action_of_connectedConstituent`
the two adjacent positive systems are obtained by adjoining $b$ or $-b$ to
$S$. The centre action theorem `discreteSeriesParameterCentreAction`
applies on the identity component of $M$. The positive roots of the
connected parameter and `wallLeviForm_residualWeight` identify its shifted
parameter with the restriction of $W$. Evaluating the central character on
the connected exponential, then applying the embedding, gives the required
tangent action.

Irreducibility and unitarity extend the sign from one nonzero eigenvector
to the entire inducing representation. The period argument makes $W$
integral. Subtracting the sum of `wallPairedRoots`, each integral, gives
integrality of $\lambda-\rho(S\cup\{b\})$. Dominance then yields
`isHarishChandraParameter_of_wallResidualSign`.

For the canonical lift `wallParameterLift` of a connected parameter,
`hasOnePairWallSeries_of_wallParameterLift` combines this result with
recognition by the embedded constituent. Under `IsConnectedRealPoints`,
`hasCayleyDecomposition_of_wallParameterLift` yields the transformed
orthogonal decomposition at exponent zero. The single-pair and sign
hypotheses are both retained.
