# Irreducible realizations of the exceptional local components

This module proves that, at every finite place `v` where the projection of the local cover is a
local homeomorphism, the local component of an exceptional character has an irreducible
realization in the sense of `KPFinitePlaceIrreducibleRealization` (module
`KPThetaWhittakerCriteriaPartA`). The mathematical content is Theorem I.2.9 a) of Kazhdan and
Patterson, *Metaplectic forms* (Publ. Math. IHÉS 59, 1984, p. 72): for exceptional inducing data
the image of the standard longest-element intertwining operator is the unique irreducible
subrepresentation of the target. The Library proves that theorem as `kpExceptionalImage`
(module `KPExceptionalImageProof`). This module defines the local component `ω_v` of `ω` at a
finite place (`kpFinitePlaceLocalComponent`), builds inducing data with central character `ω_v`
and applies that theorem.

There is no hypothesis on the residue characteristic: the result holds at every finite place,
including the places dividing `n`.

## General lemmas

### `LocalSplitData.exists_topology_eq`

Let `π : E →* G` be a homomorphism of groups, where `G` is a topological group with a basis of
open subgroups at the identity (`NonarchimedeanGroup G`). If `E` carries a group topology `τ`
for which `π` is a local homeomorphism, then there is local splitting data `D : LocalSplitData π`
with `D.topology = τ`.

`KPLocalSplitDataOfTopology` proves the existence theorem. It restricts `π` to an open
subgroup on which `π` is injective and uses the inverse on its image as the local splitting.

### `KPPrincipalSeriesCharacter.exists_centralCharacter_eq`

Let `F` be a nonarchimedean local field and `σ` a central 2-cocycle of `GL_r(F)` with values
in the `n`-th roots of unity, with `(n : F) ≠ 0`. Fix local splitting data `D` and a faithful
character `ε` of the roots of unity. Let `χ` be a character of the centre of the covered torus
`leviPreimage (BlockShape.singletons r) σ` that is continuous for `D.topology` and equals `ε` on
the coefficients. Then `χ` is the central character of some genuine principal series inducing
data: `∃ P : KPPrincipalSeriesCharacter σ D ε, P.centralCharacter = χ`.

Proof. The covered torus is of Heisenberg type (`isHeisenbergType_leviPreimage_singletons`,
Kazhdan–Patterson §0.3), so its centre has finite index. The centre is also closed, being a
centralizer, so it is open. A maximal commutative subgroup `S` exists
(`exists_maximal_commutative_between`) and contains the centre. The kernel of `χ` is open
(`isOpen_ker_of_continuous_complex_character`), so `χ` extends to a character of `S` with open
kernel (`exists_extension_isOpen_ker`, which uses the divisibility of `ℂˣ`). The pair of `S` and
this extension is the inducing data `P`.

## The local component `ω_v`

The rest of the module uses the following notation:
`D₀ = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` is the adelic cover of
`GL_{r+1}`, `σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ` is the local cocycle
at a finite place `v`, `e_v = WeilHilbertSymbol.kpFinitePlaceCoverEquiv` is the isomorphism from
the local factor of `D₀` to the extension of `σ_v`, and
`j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding` is the local embedding of the extension of
`σ_v` into the adelic cover. The covered torus is
`leviPreimage (BlockShape.singletons (r + 1)) σ_v`. The hypothesis `hcoeff` says that the kernel
homomorphisms `ρ v` send the torus defects to the inverse place pairings.

`kpFinitePlaceAdelicEmbedding_center_mem_kpPowerCenterPreimage`: under `hcoeff`, `j_v` maps the centre
of the covered torus into `kpPowerCenterPreimage D₀ c`. Proof: the local pairing
`WeilHilbertSymbol.kpFinitePlaceHilbertPairing` is the inverse of the arithmetic Hilbert
norm-residue pairing, and on diagonal matrices `σ_v` is the torus pairing
(`kpFinitePlaceLocalCocycle_diagonal`, which uses `hcoeff`). Let `z` be central in the covered
torus. Its diagonal lies in `torusScalarPowerSubgroup`, by `mem_center_leviPreimage_iff` and
`torusRadical_eq_scalarPowerSubgroup`. These use that the pairing is skew and that its radical
consists of the `n`-th powers (`hilbert_forall_eq_one_iff_exists_pow`). Hence
`j_v z ∈ kpPowerCenterPreimage D₀ c`
(`kpNumberFieldAdelicProjection_localEmbedding_diagonalUnits`).

`kpFinitePlaceLocalComponent hζ c hc ρ hJ s hs hcoeff ω v`, for a character
`ω : kpPowerCenterPreimage D₀ c →* ℂˣ`, is the character `z ↦ ω ⟨j_v z, _⟩` of the centre of the
covered torus; `kpFinitePlaceLocalComponent_apply` records this value. It is the local component
`ω_v` of `ω` used by Kazhdan and Patterson in the proof of Theorem II.2.5: `V₀(ω_v)` is built from
inducing data with central character `ω_v`. The central-character condition of
`KPFinitePlaceIrreducibleRealization` asks for exactly this agreement.

## The main theorem

The hypotheses of `kpFinitePlaceIrreducibleRealization_of_exceptional` are:

- the adelic quotient is compact;
- the lifted levels are open at almost all places (`hOpen`);
- the kernel homomorphisms send the torus defects to the inverse place pairings (`hcoeff`);
- `ω : kpPowerCenterPreimage D₀ c →* ℂˣ` is continuous for the adelic topology, equals `ε` on
  the coefficients, and satisfies `IsKPAdelicExceptionalCharacter`;
- `v` is a finite place at which the projection of the local factor of `D₀` is a local
  homeomorphism.

The conclusion is `KPFinitePlaceIrreducibleRealization hζ c hc ρ hJ s hs ε hε ω v`.

Proof.

1. On diagonal matrices `σ_v` is the torus pairing (`kpFinitePlaceLocalCocycle_diagonal`).
2. `LocalSplitData.exists_topology_eq`, applied to the local factor of `D₀` with its given
   topology, gives local splitting data there. Its pullback along `e_v⁻¹`
   (`LocalSplitData.comap`, module `CoverRingEquivTransport`) is local splitting data `Dv` for
   `σ_v`. `LocalSplitData.continuous_comap` and `LocalSplitData.continuous_comap_symm` make
   `e_v` a homeomorphism for `Dv.topology`.
3. `j_v` maps the centre of the covered torus into `kpPowerCenterPreimage D₀ c`
   (`kpFinitePlaceAdelicEmbedding_center_mem_kpPowerCenterPreimage`).
4. `χ = kpFinitePlaceLocalComponent hζ c hc ρ hJ s hs hcoeff ω v` is the character
   `z ↦ ω (j_v z)` of the centre of the covered torus. It is continuous for
   `Dv.topology`, because `j_v` is continuous under `hOpen`. It equals the coefficient character
   on the coefficients, by `WeilHilbertSymbol.kpFinitePlaceCoverEquiv_inl` and the compatibility
   of the local embeddings with the coefficients. `KPPrincipalSeriesCharacter.exists_centralCharacter_eq`
   then gives inducing data `P` with central character `χ`. In particular `P` satisfies the
   central-character condition of `KPFinitePlaceIrreducibleRealization`.
5. `P.centralCharacter` is exceptional for `σ_v` (`kpExceptionalLocalComponent`). Choose a lift
   `g` of the longest permutation matrix and a Haar measure on `kpIntertwiningSubgroup σ_v Dv _ g`
   (`exists_kpIntertwiningHaarMeasure`). `kpExceptionalImage` (Theorem I.2.9 a), b), e)) then
   gives an intertwiner `I` with `HasKPIntertwiningIntegral` whose image is the irreducible
   socle of the target. Its first component is the irreducibility of the image.

## Part (a) of Theorem II.2.5

`exists_borelWhittakerCoefficient_ne_zero_of_exceptional` is part (a) of Theorem II.2.5 of
Kazhdan and Patterson (p. 122) as stated in `KPThetaWhittakerCriteriaProperties`, under two
hypotheses: the Library statements `KPThetaFiniteComponentProperties` and
`KPExceptionalResidueProperties` for the given cover. This file does not prove them. The theorem
also uses the hypothesis `hcoeff` of `KPThetaWhittakerCriteriaStatement`. It applies
`exists_borelWhittakerCoefficient_ne_zero_of_irreducibleRealization` (module
`KPThetaWhittakerCriteriaPartA`), supplying that theorem's local input with
`kpFinitePlaceIrreducibleRealization_of_exceptional`. The continuity of `ω` and its agreement with
`ε` on the coefficients are the first two clauses of `IsKPEisensteinCharacter`. At each finite
place the local homeomorphism hypothesis is the instance of `hπ` at that place.

## Elaboration

The main theorem sets `maxHeartbeats 400000`. Several terms are written to keep elaboration
cheap:

- In `kpFinitePlaceLocalComponent` the map `z ↦ ⟨j_v z, _⟩` from the centre of the covered
  torus into `kpPowerCenterPreimage D₀ c` is a structure literal, so that the value at `z` is
  definitionally `ω ⟨j_v z, _⟩` (`kpFinitePlaceLocalComponent_apply` is `rfl`).
- The hypothesis of `kpExceptionalImage` that identifies the local pairing with the inverse
  Hilbert pairing is proved where it is used, at reducible-and-instances transparency, rather
  than passed from an earlier `have`: the two elaborated statements differ in their instance
  terms, and the default unifier then unfolds the Hilbert symbol.
- The Haar property of the measure is checked at reducible-and-instances transparency, and the
  intertwiner with its two properties is supplied at reducible transparency. This avoids
  unfolding `KPPrincipalSeriesIntertwiner`, whose types elaborated in different declarations
  contain different auxiliary proof constants.
