# Real determinant twists on a covered Levi

Module `Langlands.Covering.KazhdanPatterson.CoveredLeviRealUnitarization`.

Let `F` be a nonarchimedean local field (`IsNonarchimedeanLocalField F`). Throughout, `σ` is a central two-cocycle on `GL_r(F)` with values in the `n`-th roots of unity, `D : LocalSplitData (projection σ)` is an open local splitting of its extension, `(n : F) ≠ 0`, representations have complex scalars, and `M = leviPreimage (kpRootShape r K) σ` is the covered standard Levi attached to a set `K` of simple roots, with the subgroup topology from `D.topology`. The real twists are the characters `coveredLeviBlockRealPowerCharacter B σ a`, the product over the blocks of the real powers `|det m_i|^{a_i}` of the normalized absolute values of the block determinants of the linear projection.

## Declarations

- `kpLeviDeterminantOrder` is the homomorphism from `M` to `Fin B.length → Multiplicative ℤ` sending `x` to the tuple of valuations of the block determinants of its linear projection. It is surjective, and `ker_kpLeviDeterminantOrder` identifies its kernel with the determinant-unit subgroup `kpLeviDeterminantUnit σ K`.
- `exists_coveredLeviBlockRealPower_unitaryCentralCharacter`: if a representation `ρ` of `M` has the center act by a character `χ` with open kernel, some real block determinant twist of `ρ` has a unitary central character (`UnitaryCentralCharacter`).
- `exists_kpLeviCentralCharacter`: an irreducible smooth representation of `M` has a central character with open kernel.
- `kpLeviCuspidal_unitarizable_of_unitaryCentralCharacter`: an irreducible representation of `M` that is cuspidal in the sense of `IsKPStandardCuspidal` and has a unitary central character is unitarizable.
- `exists_kpLeviCuspidalRealUnitarization`: every irreducible cuspidal representation of `M` becomes unitarizable after a real block determinant twist.

## Proofs

The block determinant orders give a surjection onto the integral lattice. Its kernel on the center is compact: the block projections of a central element are scalar matrices, the order condition makes their entries valuation-ring units, and the block projection is proper. The determinant-unit subgroup and the center generate a subgroup of finite index, so the image of the center has finite index in the lattice. `CentralUnitarization` extends the norm of the central character from that image to a positive character of the lattice and inverts it. The logarithms of the values of this character on the coordinate generators, divided by the logarithm of the residue cardinality, give the real exponents, so the inverse becomes a real block determinant twist.

Renard's Schur lemma (`Renard.Smooth.centralCharacter`) gives the central character of an irreducible smooth representation. Its kernel is open because it contains the central part of the stabilizer of a nonzero vector.

For an irreducible cuspidal representation, `kpLeviHarishChandraForward` gives smooth-dual coefficients with compact support on the determinant-unit subgroup. Since the determinant-unit subgroup and the center generate a subgroup of finite index, the norms of the coefficients, which descend to `M / Z(M)` under a unitary central action, have compact support there. `UnitaryCentralCharacter.compactRestrictionPositiveForm` integrates the descended coefficient products against right Haar measure on `M / Z(M)` and obtains an invariant positive definite Hermitian form. Compact open subgroups of `M` inside every neighbourhood of the identity supply its remaining hypothesis. A real block determinant twist is trivial on the determinant-unit subgroup, so it does not change these coefficients. The twisted representation is still smooth and irreducible, and the same construction applies to it after the central-character normalization.

## Sources

This is the covered-Levi analogue of the argument in the proof of Renard, *Représentations des groupes réductifs p-adiques* (French version of 9 July 2026), Theorem VI.8.5, printed pp. 193–194: the modulus of the central character is extended along a finite-index lattice inclusion and inverted, which writes a supercuspidal representation as a real unramified twist of one with unitary central character, hence unitary by Theorem VI.2.1, printed pp. 137–139, and Lemma IV.3.2, printed p. 100. Renard applies this normalization to the inducing representation in the closing paragraph of the proof of VII.1.3, printed p. 226. The opening paragraph of that proof, printed p. 224, instead normalizes the central character of the induced representation by a character of the ambient group, whose restriction twists the inducing representation. Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Proposition 6.10(1), printed p. 1081, apply Renard's VII.1.3 to the covered Levi of a two-block shape.

`coveredLeviBlockRealPowerCharacter_comp_determinantUnit` gives the restriction of the real block-power character to the determinant-unit subgroup.
