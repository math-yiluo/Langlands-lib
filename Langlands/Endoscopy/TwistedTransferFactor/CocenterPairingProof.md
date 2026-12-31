# Independence of the torus presentation

In `torus_natural` the source and target of the morphism both carry proofs of `IsTorus`. These supply the two hypotheses of naturality in the [torus correspondence](../TransferFactor/ToralRelativeStatements.md).

`cocenterPairing` proves [CocenterPairingStatement](CocenterPairing.md). The proof derives the result from the torus correspondence by comparing presentations through the quotient by the derived subgroup.

## Pullback and lifting

`restrict_comp` and `restrict_id` use functoriality of the algebraic fundamental group and the identity comparison for a fixed choice of maximal torus. `act_pull` uses Galois equivariance of this functor, so precomposition preserves the cocycle equation. When the map on fundamental groups is bijective, precomposing with its linear inverse gives the inverse on complex points. `lift_unique` lifts each value of a cocycle and checks the equation after applying the injective pullback.

## The torus square

`on_lattice` uses the intertwining property of `torusToFundamental` to transport a cocycle to the cocharacter model. For $g:T\to U$ the last clause of `torusFundamental` with the whole torus $U$ as maximal torus identifies the two maps $X_*(T)\to\pi_1 U$. `torus_natural` now applies naturality of the given correspondence and `rationalCoeffEquiv_map` to obtain equality on rational points. `via_iff` uses this for any presentation of a torus character and takes the identity presentation for the converse.

## The universal presentation

`via_unique` takes the quotient $q:G\to T$ from `cocenterQuotientExistence`. For simply connected derived subgroup, `cocenterClasses` gives bijectivity on integral fundamental groups. Lift the parameter uniquely to $b$ on $T$ and pull the torus character back along $q(F)$. For any second presentation $f:G\to U$ with parameter $c$, `exists_factor_cocenterQuotient` gives $f=g\circ q$. Then $g^*c=b$ by uniqueness of the lift, and the torus square proves equality of the two characters. Finally `via_pull` composes a presenting morphism with the map from the new source. This last argument needs no assumption on the derived subgroup.
