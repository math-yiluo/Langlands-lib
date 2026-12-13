# The metaplectic tensor character on determinant-power tuples

`kpMetaplecticTensorCharacter` proves `KPMetaplecticTensorCharacterStatement`,
the full-block character consequence of Zou's Corollary 2.4. Under the
Hilbert pairing and Steinberg cover hypotheses of that statement, let
\(\tau\) be an admissible genuine metaplectic tensor product of the
irreducible admissible genuine block representations \(\pi_i\). If the
full block characters have local values \(a_i\) at lifts \(y_i\) with
\(n\)-th power determinants, then the full covered Levi character has value
\[
 \frac{\prod_i d_F(d_{r_i})}{d_F(d_r)}\prod_i a_i
\]
at their image under the given block comparison. Here
\(d_s=\gcd(n,s-1+2sc)\) and \(d_F(d)=d|d|_F^{-1/2}\).

The proof uses the same comparison map throughout. Let \(N\) be the
subgroup of determinant-power tuples in the product of the block covers,
and \(\varphi\) the map `coarseLeviPowerMap` from \(N\) to the covered Levi.
The diagonal formula for the cocycles and the skew symmetry and radical
of the pairing allow `exists_piRepresentation_equiv_coarseLeviPowerMap`
to identify \(k>0\) copies of the pullback of \(\tau\) with \(D\) copies
of the restricted external product. The accompanying index equality gives
the displayed real multiplier as \(D/k\) by `TensorCharacter.multiplier`.

The lemma `assembly_topology` proves openness of \(N\) from the openness
of each block condition. Passing to the individual power subgroups is a
homeomorphism. The presentation projection is an open quotient, and the
covered power Levi is identified homeomorphically with an open subgroup
of the covered Levi. Their composite \(\varphi\) is continuous and open.
Intersecting \(N\) with the product of the open images of the local
splittings gives an open subgroup on which \(\varphi\) is injective.
Indeed, projecting an equality to the linear group and using injectivity
of the Levi embedding recovers the block projections. Each projection
is injective on its splitting image.

The block covers are second countable by `localSplit_secondCountableTopology`.
Applying `hasTwistedCharacterValue_external` with identity operators gives
\(\prod_i a_i\) on the full product. Finally `TensorCharacter.transfer_subgroup`
transfers this value to the covered Levi at \(\varphi(y)\), viewed in the
statement through `coveredLeviPowerEquiv`. The argument compares local
distributions for arbitrary Borel Haar measures and requires no regularity
hypothesis on the tuple.
