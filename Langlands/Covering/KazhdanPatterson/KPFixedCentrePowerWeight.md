# Sector weights for tests on regular powers

`KPTraceCoverData.HasPowerWeight` describes the weight of a summand for a family of pairs realizing the local identities of `RealizesPowerTraces` on a finite set $Y$. At every other place, including infinity, the averaged covered test is fixed. The full central character and central measure are also fixed. If $f_v$ are the prescribed tests and $b_v$ are the covered multipliers in those identities, the formula is

$$w_j = z \prod_{v\in Y} b_v\,\operatorname{tr}\pi_v(f_v).$$

The distributions use the specified local Haar measures. The scalar $z$ is independent of the prescribed tests, the realizing pairs and the multipliers. The formula only applies to weights and local identities that exist.

`KPTraceCoverData.exists_powerWeight` proves this property from a reference family of sector weights on a restricted tuple, a compatible central character, and genuine irreducible admissible models isotypic on the summand. It assumes the nonzero finite quotient measure and the topology and Haar measure conditions in its signature.

The argument uses `kpTraceCover_fullProducts` to realize restricted tests in the same central sector. The finite places inject into the places of the number field. At these indices `traceLocalHomeomorph` identifies the restricted product coordinates with the twisted local covers, compatibly with the adelic embeddings. Unimodularity of the local covers and commutativity of the centres supply right invariance. Apply `HasKPSectorWeights.exists_twisted_factor` with these data. The two quotient characters agree by lifting central elements using `kpTraceSplit_center_iff`. Each realizing pair supplies a compact covered factor in the twisted coordinates. Genuineness makes its trace equal to the prescribed trace times the corresponding multiplier, giving the formula above. The size and nonvanishing of $z$ are separate questions.
