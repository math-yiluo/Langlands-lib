# Nonvanishing Whittaker coefficients from a local cuspidal piece

This module proves a one-place version of the local-to-global step in Kazhdan and Patterson's
proof of part (a) of Theorem II.2.5 of *Metaplectic forms* (Publ. Math. IHÉS 59, 1984). In the
source the cuspidal piece `V_{d-1}` on the mirabolic cover is introduced on p. 123, and the global
argument from it (pp. 123–126) is semilocal: it uses a finite set `S` of places containing the
archimedean places and at least one nonarchimedean place, the tensor product `T_S` of the local
cuspidal pieces, a Fourier expansion on the cover of the mirabolic group over `S` following
Theorem 1 of Piatetski-Shapiro's *Euler subgroups* (their reference [40]), and the density of
`Γ_S^* P̃_S Z̃_S⁰` in `G̃_S`. Here the argument is made at a single finite place. Let `v` be a
finite place of a number field `K`. A representation `π` of the local cover at `v` may have a
cuspidal piece on the mirabolic cover. If it does, then every nonzero automorphic realization of
`π` on the adelic cover has a function with a nonzero Whittaker coefficient. The same holds for
every space of automorphic functions that is isotypic of type `π`. The Lean statements and proofs
are this module's own; all results are proved.

## The radical of a two-block shape

Let `F` be a nonarchimedean local field, `σ` a central extension of `GL_{r+1}(F)` by
`rootsOfUnity n F`, `D : LocalSplitData (projection σ)` and `hn : (n : F) ≠ 0`.

- `kpTwoBlockRadicalOfShape σ D hn h`, for `h : a + b = r + 1`, is the lifted unipotent radical
  `kpTwoBlockRadical σ D hn a _ _` of the standard parabolic of block shape `(a, b)` when
  `0 < a < r + 1`, and the trivial subgroup otherwise. This indexes the radicals by the block
  shapes `h : a + b = r + 1`, the indexing used by the adelic constant terms.
- `kpTwoBlockRadicalOfShape_of_pos`: for `0 < a` and `0 < b` it equals
  `kpTwoBlockRadical σ D hn a _ _`.

## The main theorem

`exists_borelWhittakerCoefficient_ne_zero_of_kpWhittakerCuspidalPiece`. The setting is the one
of `KPThetaWhittakerCriteriaStatement`. `K` is a number field containing a primitive `n`-th
root of unity (`hζ`), and `D₀ = kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` is the tame
adelic cocycle data for `GL_{r+1}`, with its adelic topology. `σ` lifts the rational points
`GL_{r+1}(K)` to the adelic cover, over the rational embedding (`hσ`).
`U = kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ` is the family of lifts of the
unipotent radicals used to define Whittaker coefficients. At the finite place `v`:

- `σv = kpFinitePlaceLocalCocycle hζ v c hc ρ` is the local cover of `GL_{r+1}(K_v)`, and
  `jv = kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs` its embedding into the adelic cover;
- `Dv : LocalSplitData (projection σv)`;
- `π` is an irreducible representation of `σv.Extension` on a complex vector space `V`: every
  `π`-stable subspace other than `⊥` is `⊤`;
- `hcusp : KPWhittakerCuspidalPiece σv Dv _ π` (module `KPWhittakerCuspidalPieceStatement`): a
  nonzero subspace `W`, stable under the preimage of the mirabolic subgroup and contained, for
  every `0 < m < r + 1`, in the span of the vectors `π u w - w` with `u` in the lifted radical
  of shape `(m, r + 1 - m)` and `w ∈ W`;
- `T : V →ₗ[ℂ] (D₀.cocycle.Extension → ℂ)` is nonzero, each `T x` is continuous and left
  invariant under `σ γ`, and `T (π g x) e = T x (e * jv g)`.

Let `ψ` be a continuous character of `𝔸_K`, trivial on `K` and not identically `1`. Then
`borelWhittakerCoefficient U ψ (T x) ≠ 0` for some `x ∈ V`.

The theorem does not assume that `π` has a nonzero Whittaker functional. In Kazhdan and
Patterson's argument (p. 123) the cuspidal piece is the last piece `V_{d-1}` of a filtration of
the local component as a representation of the mirabolic cover, analogous to Bernstein and
Zelevinsky's [3] 3.5, and it is nonzero when the Whittaker space is nonzero. The Library statement
`KPWhittakerCuspidalPieceStatement` formulates the existence of such a piece for covers.

## Proof

Suppose that `borelWhittakerCoefficient U ψ (T x) = 0` for every `x`. Write `L` for the
compatible Borel lift `CompatibleBorelLift.ofSplitting` of `U`, built from the facts that the
kernel of the adelic projection is central, killed by the `n`-th power, and that the projection is
surjective. Let `H = kpPlaceMirabolicPreimage D₀ v` be the elements whose coordinate at `v` is
mirabolic, and `R h = kpTwoBlockRadicalOfShape σv Dv hn h`. Then
`CompatibleBorelLift.eq_zero_of_cuspidalPiece` (module `LocalCuspidalPiece`) applies with
`G₀ = σv.Extension`, `j = jv`, `P₀ = kpMirabolicPreimage σv` and the subspace `W`:

- `H` contains `L(N(𝔸_K))` (`mem_kpPlaceMirabolicPreimage_of_mem_upperUnipotent`) and every
  `σ γ` with `γ` mirabolic (`mem_kpPlaceMirabolicPreimage_of_isMir`);
- for `a, b > 0`, `jv` maps `R h` into the lifted radical `U.lift h`
  (`exists_kpFinitePlaceAdelicEmbedding_eq_of_mem_kpParabolicTriple_U`, module
  `KPTwoBlockRadicalAdelicLift`);
- every `e ∈ H` is `y * jv g` with `y` trivial at `v` and `g` mirabolic
  (`exists_eq_mul_localEmbedding_of_mem_kpPlaceMirabolicPreimage`, transported along
  `kpFinitePlaceCoverEquiv` with `kpFinitePlaceCoverEquiv_right`), and such `y` commutes with
  `jv g` for every `g` (`mul_localEmbedding_comm_of_placeCoordinate_eq_one`);
- `W` is `P₀`-stable and lies in the spans required for all shapes with `a, b > 0`
  (`kpTwoBlockRadicalOfShape_of_pos` and `hcusp`).

So `T w` vanishes on `H` for every `w ∈ W`. In particular `T w` vanishes at every point whose
coordinate at `v` is `1`; since `T w` is continuous and left invariant under the rational
points, `kpNumberField_eq_zero_of_forall_placeCoordinate_eq_one` (module `AdelicPlaceVanishing`)
gives `T w = 0`. Thus `W ≤ ker T`. The kernel is `π`-stable by the intertwining property, and it
is not `⊥` since it contains `W ≠ ⊥`, so `ker T = ⊤` by irreducibility and `T = 0`, a
contradiction.

## Isotypic spaces of automorphic functions

`exists_borelWhittakerCoefficient_ne_zero_of_isRightTranslationIsotypic`. The setting is the one
of the main theorem, with `π` irreducible and with a cuspidal piece `hcusp`. Let `S` be a set of
functions and `θ` a map such that every `θ f` with `f ∈ S` is continuous for the adelic topology
and left invariant under `σ`. Suppose that the span of the `θ f`, `f ∈ S`, on which the local
cover acts by right translation through `jv`, is isotypic of type `π`
(`IsRightTranslationIsotypic`, module `KPThetaFiniteComponentStatement`). Then for every
continuous character `ψ` of `𝔸_K`, trivial on `K` and not identically `1`, some `f ∈ S` has
`borelWhittakerCoefficient U ψ (θ f) ≠ 0`.

In `KPThetaFiniteComponentProperties` this isotypic property is the conclusion for the residues
`θ` on the sections `𝓕₀(ω)`. There `π` is the image `V₀(ω_v)` of the standard intertwining integral.

Proof: the isotypic property gives a nonzero `T : V → (E → ℂ)` with values in the span and
`T (π g x) = R(jv g) (T x)`, `R` denoting right translation. The span lies in
`continuousRationalInvariantFunctions σ` (module `BorelWhittakerSpan`), so every `T x` is
continuous and left invariant under `σ`. The main theorem gives `x` with
`borelWhittakerCoefficient U ψ (T x) ≠ 0`. If every `θ f` had vanishing coefficient, then
`borelWhittakerCoefficient_eq_zero_of_mem_span` would give vanishing on the whole span, in
particular for `T x`. That theorem is applied with the canonical lift `borelUnipotentSplitting` of
`N(𝔸_K)`. This lift is continuous because the adelic projection is a local homeomorphism
(`kpNumberFieldAdelicProjection_isLocalHomeomorph`), compatible with the block lifts
(`isCompatibleBorelLift_splitting`), and equal to `σ` on `N(K)` (`borelUnipotentSplitting_rational`).
