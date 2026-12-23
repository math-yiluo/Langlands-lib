# Transport of multipliers before stable descent

In the separation argument of Arthur, *A stable trace formula III*, §4, pp. 49–53, the scalar on a parameter must pass to the parameters over it on auxiliary groups. For the recursive evaluations in *A stable trace formula I*, (7.11), it matters which part of that argument uses stability in smaller rank.

`Parameters.Transport b` relates pairs of projected tests, indexed by a grouping of parameters and a radius. At nonnegative radii each related pair realizes the ordinary scalar law for $b$ pulled back along the grouping. At a proper datum the two transfers must admit lifts related at the composed grouping and the shifted radius. `Transport.of_operators` constructs such a relation from the graphs of operators with the ordinary scalar law and one-step commutation in the transfer quotient, on groupings closed under pullback.

`P.NullThrough n` requires the auxiliary kernel condition on grouped slices at nonnegative radii for every site of rank at most $n$. At a site of rank $n$ this condition tests distributions on groups of strictly smaller rank. `Transport.lifted` inducts down the rank, using the given kernel condition at the site and choosing the two lifts at each link by the transport condition. Their ranks decrease and the shifted radii remain nonnegative. This supplies the data of `Lifted`.

`Transports.actsOn` applies this proof to each Fourier–Laplace multiplier of the finite-level action. The one-step transport conditions and the bound on ranks are separate hypotheses. The module does not prove the ordinary scalar laws or commutation with transfer.
