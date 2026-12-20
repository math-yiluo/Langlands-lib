# Complete reducibility of local parameters

`Langlands.Endoscopy.Parameter.CompleteReducibilityStatement` states two consequences of the parameter conditions in `LocalGL`. Fix a prime $p$, a `PadicField` $F$ over $p$ in any universe, an `Extension F` in `LocalFactor.CommonClosure`, and any natural number $n$. Write $W$ for `weilSubgroup F E`. In the coordinates of `matrixObject` from `WeilConstituents`, the two assertions are as follows.

* Each nonarchimedean `LRep` acts completely reducibly on $\mathbb C^n$ as a representation of $W\times\mathrm{SL}_2(\mathbb C)$.
* Each nonarchimedean `ARep` acts completely reducibly on $\mathbb C^n$ as a representation of $(W\times\mathrm{SL}_2(\mathbb C))\times\mathrm{SL}_2(\mathbb C)$, in Deligne then Arthur order.

Here `IsSemisimpleRepresentation` means that every invariant subspace has an invariant complement. This includes $n=0$. `LRep` requires continuity and individual semisimplicity on $W$ and polynomial entries on the Deligne group. `ARep` has the analogous requirements with joint polynomial entries and also requires relatively compact Weil image. The first assertion imposes no bound on this image.

This is an internal consequence of those definitions and the structure of the local Weil group. Finite inertia image gives a cyclic subgroup of finite index in the Weil image. The pointwise test there gives complete reducibility by commuting semisimplicity and finite-index ascent. An equivariant projection can then be averaged over a compact form of each special linear factor, with polynomiality extending equivariance to the complex group. The conclusions supply the full group hypotheses for comparisons by characters.
