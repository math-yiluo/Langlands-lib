# Principal transfer of virtual characters in both index conventions

`LocalIndex` changes the principal matching relation by rescaling the connected classical test. This module gives the corresponding change of coordinates for a finite virtual character in `LocalAubertTransfer`. The two changes let the same pair of twisted distributions be used in either convention.

For a group $H$ let $c_H$ be `B.correction H`. It is 2 at the split even orthogonal group of degree zero and 1 elsewhere. `rowVirtualEquiv H` multiplies the coefficient vector by $c_H^{-1}$. This linear equivalence uses only the nonvanishing of the correction.

`pointVirtualPacket` forms the finite packet sum at a representative using the reciprocal index of the identity subgroup of points. Its evaluation at the representative shifted by the Arthur element is `pointDistribution`, by linearity and evaluation of each singleton. Under `TrivialEndpoint`, `localIndex` gives
$$
  \operatorname{index}_{\rm row}(H)=c_H\operatorname{index}_{\rm points}(H).
$$
Thus `rowVirtualEquiv_pointVirtualPacket` identifies the rescaled coefficient vector with `Spectrum.virtualPacket` at the same representative, even when labels repeat.

The equivalence `Transfers.principalAubert_row_iff` applies to all finite virtual characters and the duality of any family of Aubert models. For a connected test $t$, the ordinary character of $c_H^{-1}v$ on $t$ equals the character of $v$ on $c_H^{-1}t$. The same equation holds after duality since the inner and outer distributions of the model are linear in the test. Both equations follow by expanding a finite linear combination. Reindex the universal quantifiers over $v$ and $t$ by the two invertible scalings in the premise and conclusion of `PrincipalAubert`. The matching predicates then agree by the definition of `Transfers.row`. This step needs no endpoint assumption and leaves both twisted distributions unchanged. The equivalence transports a compatibility proved in either convention without asserting compatibility for an arbitrary matching relation.
