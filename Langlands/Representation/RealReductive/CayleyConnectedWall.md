# Wall induction on connected groups of inner type

`RealReductiveGroup.HasWallDoubling` groups together the two identities
of `CayleyCommonParameter` for a real root triple whose inverse Cayley
Cartan is compact. Fix a parabolic pair $Q$ with split part given by
the original Cartan, and a wall parameter $\lambda$ regular on compact
roots as in `IsCompactRegularWall`.

* For a signed wall coefficient of $Q$ satisfying `IsWallLeviLimit`,
  normalized induction at zero has an orthogonal sum of two irreducible
  unitary limits at $\lambda$.
* For a finer pair $P$, take a unitary coefficient $\sigma$ on its zero
  Levi and an imaginary exponent $\nu$ vanishing on the split part of
  $Q$. Assume that the regular element of $Q$ lies in the closed chamber
  of $P$. Suppose that the transport of $\sigma$ to the inner pair is
  induced from the signed component extension specified by
  `IsComponentExtensionInduction`. If the corresponding connected inner
  induction has a sum of $n$ limits at the restricted parameter, then
  normalized induction of $\sigma$ at $\nu$ has a sum of $2n$ limits
  at $\lambda$.

`hasWallDoubling` proves both identities assuming just topological
connectedness of the ambient real reductive group. This allows the
identities to be applied inside identity components with the inherited
realization.

## Proof

First combine `hasLimitSumAt_of_wallLeviLimit` and
`hasLimitSumAt_of_innerInduction` under `IsConnectedRealPoints`.
The proof uses the change of hypothesis from `InnerOrbitalExtension`
to replace this condition by `DenseInner`, which requires inner type
and polynomial density of the identity component in the represented
image. The tactic replays the affected proofs with the new hypothesis,
using the polynomial vanishing and Levi density lemmas there. In the
version of `leviGroup_isConnectedRealPoints` taking a separate hull
centralizer theorem, keep the type of that theorem unchanged and
prove the new conclusion directly using `InnerOrbital.levi`. This
works because the represented Levi is the centralizer of the split
part in the represented image. The kernel checks the resulting lemmas.

Finally `isInnerType_of_connectedSpace` supplies inner type and
`InnerOrbital.of_connected` supplies the density for the group itself.
