# The character on a reductive group

The [torus correspondence](../TransferFactor/ToralRelativeStatements.md) enters the multiplication and boundary arguments on the presenting torus. Its `IsTorus` witness supplies the pairing laws in each argument.

`reductivePairing` proves [ReductivePairingStatement](ReductivePairing.md). It uses the [independence of torus presentations](CocenterPairingProof.md) on groups with simply connected derived subgroup.

## Descent

Fix a z-extension $Z\xrightarrow{i}J\xrightarrow{p}G$. By `centralTorusFundamentalExactness.zExtension`, the composite of the two maps on algebraic fundamental groups vanishes. Thus the pullback of the central parameter along $p$ restricts to the identity on $Z$. The character on $J(F)$ given by `via_unique` pulls back along $i$ to the corresponding torus character, by `via_pull` and `via_iff`. The identity parameter is the coboundary of the identity, so this character of $Z(F)$ is trivial.

The lemma `rationalPoints_ker_eq_range_of_fppfQuotient` identifies the entire kernel of $p(F)$ with this image of $Z(F)$. The theorem `zExtensionPointSurjectivity`, applied over the ground field and transported from affine points, gives surjectivity. In `at_exists`, `MonoidHom.liftOfSurjective` therefore descends the character to $G(F)$.

## Comparison and pullback

For two extensions, `at_equal` pulls both presentations to a common dominating extension. The fundamental group maps compose and so do the maps of rational points. Uniqueness upstairs and surjectivity on rational points give equality downstairs. This proves the single-extension test by using `at_exists` for each other extension. A z-extension exists for every connected reductive group, giving `pairs_unique`.

`pairs_of_via` composes a torus presentation with each z-projection. Given a homomorphism, `pairs_pull` uses `zExtensionMorphismDomination` to lift it from a refinement of a source extension to a target extension. The single-extension test then applies to the refinement.

## Group law

On a group with simply connected derived subgroup, `via_mul` lifts both cocycles through the same cocenter quotient. Uniqueness identifies both characters with those from these particular presentations. The product formula follows from the torus pairing after transport to cocharacters. For a coboundary, `via_boundary` lifts its defining point through the isomorphism on dual centres and uses Galois equivariance and triviality of the torus pairing on coboundaries. Testing on each z-extension gives the two laws on the original group.
