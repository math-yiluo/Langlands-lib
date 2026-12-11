# Orbit mass sums and orbital integrals of saturated indicators

For a group `P` acting on a set `X` and a measure `m` on `P`, `orbitMassSum X m`
is the sum, over the orbits, of the reciprocal mass of the stabilizer of a chosen
point of each orbit (as an extended nonnegative real). When `m` is two-sided
invariant, conjugate stabilizers have the same mass
(`measure_stabilizer_smul`), so the sum does not depend on the chosen points
(`orbitMassSum_eq_tsum_reps`). `orbitMassSum_congr` transports it along an
equivariant bijection whose group isomorphism carries one measure to the other.

Fix a group `G`, an endomorphism `θ` and an element `δ`. For a subgroup `K` and a
set `S`, `saturatedFixedCosets θ δ K S` is the set of left cosets `xK` having a
representative whose twisted conjugate `x⁻¹ δ θ(x)` lies in `S`, with the left
action of the twisted centralizer of `δ`. For `S = K` these are Kottwitz's fixed
cosets. When `S` is stable under twisted conjugation by `K`, the orbits of the
twisted centralizer on these cosets are the contributing double cosets
(`saturatedDoubleCosetsEquiv`).

For a compact open subgroup `K`, the orbit function of the indicator of such a
`K`-saturated set `S` is the indicator of `saturatedPiece`, the union of the
contributing double-coset pieces of the quotient of `G` by the twisted
centralizer. Hence the twisted orbital integral of the indicator of `S` is the
quotient measure of that piece (`twistedOrbitalIntegral_saturated`). For a
closed twisted centralizer and compatible Haar, centralizer and quotient
measures, `measure_saturatedPiece_eq` evaluates the piece as `μ(K)` times
`orbitMassSum` of the saturated cosets, using the compact-open double coset
formula `IsCompatible.measure_compactOpenDoubleCoset`.

The last section treats the sets used for Labesse's elementary functions. For
subgroups `K`, `M` and an element `t`, `elementarySet θ K M t` is the
`K`-saturation of `(K ∩ M) t` under `θ`-twisted conjugation. `LeviDescent θ K M t`
says that every twisted conjugation `y⁻¹ (m₁ t) θ(y) = m₂ t` between two elements
of `(K ∩ M) t` has `y ∈ M`. Assume that `θ` preserves `M`, that `t` commutes with
`θ(M)`, and that `LeviDescent` holds. Then, for `m₀ ∈ K ∩ M`,
`leviCentralizerEquiv` identifies the twisted centralizer of `m₀ t` in `G` with
the twisted centralizer of `m₀` in `M` for the restricted twist `leviTwist`. The
map `leviCosetEquiv` is a bijection from the twisted fixed cosets of `m₀` for
`K ∩ M` in `M` onto the saturated cosets of `m₀ t` for the elementary set. Thus
the orbital integral of the elementary set at `m₀ t` is computed inside `M`, as
in the proof of Proposition 3 of the source.

J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement
de base stable*, Duke Math. J. **61** (1990), §2, printed pp. 521–522, Lemmas 1–2
and the proof of Proposition 3. `labesse-1990-fonctions-elementaires`, SHA-256
`ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`. The double
coset formula follows R. E. Kottwitz, *Base change for unit elements of Hecke
algebras*, Compositio Math. **60** (1986), §1, printed pp. 240–241.
`kottwitz-1986-base-change-unit-elements`, SHA-256
`c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`.
