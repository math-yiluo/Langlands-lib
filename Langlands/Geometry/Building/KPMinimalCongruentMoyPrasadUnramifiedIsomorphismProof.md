# Proof of KP Theorem 13.5.1 (1) over `F` and over `F^ur`

`Langlands.Geometry.Building.minimalCongruentMoyPrasadUnramifiedIsomorphism` proves
`MinimalCongruentMoyPrasadUnramifiedIsomorphismStatement.{u}` for arbitrary `u`.

The statement quantifies over the following data and hypotheses, and the proof introduces each of
them. Let `F` be a nonarchimedean local field and `G` an affine group scheme over `F`, and let `P`
be parahoric building data for `G`. The hypotheses are:

- `hG : MoyPrasadModelStatement.{u}`, the existence of depth models. The depth models
  `P.moyPrasadModel hG hP h x t` and the lattices `P.moyPrasadLie hG hP h x t` are the ones
  chosen from `hG`. The proof works with whatever witness `hG` is supplied; it does not replace
  it with the Library theorem `moyPrasadModel`.
- `hP : P.SatisfiesApartmentAxioms`, the apartment axioms for `P`.
- `h : P.MinimalCongruentCentralizerOrder`, the minimal-congruent centralizer order hypothesis
  that defines the groups `P.minimalCongruentMoyPrasad h x t`.

Fix a point `x` of the apartment of `P` and depths `0 < r ≤ s` satisfying one of the three
alternatives of `MoyPrasadAlternative`. The proof passes `hG`, `hP` and `h` unchanged into the
proof of each alternative. The other comparison results it needs are Library theorems, imported
by their Lean names. Write
`K = inertiaFixedField F` and `L = P.unramifiedApartmentLift.2` for the chosen lift. Over `K` the
depth groups are `L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) t` and
the Lie lattices are the lattices of the base-changed depth models
`(P.moyPrasadModel hG hP h x t).baseChangeUnramified`.

## The two inclusions

At every depth `t` the group inclusion is
`P.rationalExtend_mem_moyPrasad_inLift_iff` with `moyPrasadUnramifiedLiftTransport` (backward
direction). The lattice inclusion is
`IntegralModel.baseChangeMap_mem_lieLattice_baseChangeUnramified_iff` for the depth model
(backward direction). Both proofs are the same in all three alternatives.

## Assembly from parts

The private lemma `unramifiedIsomorphism_of_parts` is abstract: for groups `Γ₀ → Γ`, lattices
`M₀ → M` and filtrations `J₀, J, A₀, A`, it turns the two inclusions, a homomorphism over `K`
into an equal family `V = A` of lattices, a homomorphism over `F`, their surjectivity and
kernels and their square `MoyPrasadHom.Commutes` into the conclusion of the statement. Each
alternative supplies these parts.

## Alternatives (1) and (2)

`equivariantFamily` applies `moyPrasadEquivariantFamily` to the published proofs of its six
inputs: `moyPrasadCongruenceExistence`, `moyPrasadCongruenceEquivariance`, the two parts of
`moyPrasadProductExistence` applied to `unramifiedMoyPrasadOrderedFactors`,
`unramifiedMoyPrasadRestrictionAssembly`, `unramifiedMoyPrasadLieGrading` and
`unramifiedMoyPrasadRootComparison` (the second part applied further to
`moyPrasadUnramifiedLiftTransport`, `unramifiedMoyPrasadProductEquivariance` and
`unramifiedMoyPrasadProductGalois`), the last component of `moyPrasadProductEquivariance`, and
`moyPrasadUnramifiedLiftTransport`. At the point `x`,
`exists_comparison` reads off a surjection `φ` over `F` with kernel `P_{x,s}` and
`P.HasUnramifiedMoyPrasadComparison` at the chosen lift.

`isomorphism_of_comparison` takes such a comparison `C` and feeds the parts to
`unramifiedIsomorphism_of_parts`:

- the homomorphism over `K` is `C.hom`, and its surjectivity and kernel are `C.isQuotientHom`;
- the lattices of `C.hom` are those of `L`, and `C.lieLattices_eq` identifies them with the
  base-changed model lattices;
- the square is the last component of `C.isCompatible`.

The two inclusions are proved as in the section above. They are not read off
`C.isCompatible`, because unifying its lattice component with the statement is slow.
`isomorphism_of_family` combines `exists_comparison` and `isomorphism_of_comparison`.

## Alternative (3)

Here `s ≤ 2r` and `2r ≤ r + 1`, so `s ≤ r + 1`.

`exists_assembled_unramified` specializes `unramifiedMoyPrasadAssemblyStatement` to the chosen
lift, to the base-changed depth models at `r` and `s`, to the group `Aut(K/F)` acting by
`rationalConjugate` on points and by the coefficient action `lieAction` on the Lie algebra. Its
two inputs are:

- the Galois-compatible torus comparison from `unramifiedCentralizerTorusGalois`, using
  `s ≤ r + 1`;
- the Galois-compatible root-block comparisons from `unramifiedRootBlockGalois`, using the
  smoothness of the base-changed models (`baseChangeUnramified_smooth`) and
  `P.moyPrasadModel_unramifiedIntegralPoints`.

The result is a surjection `φK : G(K)_{x,r} → 𝔤(K)_{x,r}/𝔤(K)_{x,s}` with kernel `G(K)_{x,s}`,
whose square with every `σ ∈ Aut(K/F)` commutes. The private lemma `lieAction_apply`
identifies `lieAction` with `genericLieGaloisConjugate`. The private lemma
`galoisCompatibility_congr` transports the Galois squares along these identifications.

`exists_base_of_galoisCompatible` descends `φK` to `F`:

1. **Values on points over `F`.** Take `g ∈ P_{x,r}` and a representative `X` of `φK(g)`.
   Because `g` is fixed by every `σ` (`rationalConjugate_rationalExtend`), the Galois square
   puts `σX − X` in `𝔤(K)_{x,s}`. Then `exists_baseChange_sub_mem_of_conjugate_sub_mem_unramified`
   gives `Y` over `𝒪_F` with `d(Y) − X ∈ 𝔤(K)_{x,s}`, and `Y ∈ 𝔤_{x,r}` by the lattice
   criterion.
2. **Descended homomorphism.** The private lemmas `exists_commutes_of_lift`, `mk_eq_of_mk_map_eq`
   and `ofAdd_mk_eq_iff_sub_mem` define `φ(g)` as the class of `Y`. They show that `φ` is a
   homomorphism commuting with `φK` on representatives, since the depth-`s` lattice over `F` is
   the preimage of the one over `K`.
3. **Surjectivity.** Given `Y ∈ 𝔤_{x,r}`, take `gK` with `φK(gK)` the class of `d(Y)`. The
   Galois square (with `genericLieGaloisConjugate_baseChangeMap`) and the kernel of `φK` put
   `gK⁻¹ σ(gK)` in `G(K)_{x,s}` for every `σ`. Then
   `IntegralModel.hasRationalCosetRepresentatives_baseChangeUnramified` for the smooth depth-`s`
   model, whose special fibre is connected, gives `g₀` over `F` with `g₀ = gK k`, `k ∈ G(K)_{x,s}`.
   Hence `φK(g₀) = φK(gK)`, and `surjective_of_commutes` concludes.
4. **Kernel.** `ker_eq_of_commutes` uses that `P_{x,s}` is the preimage of `G(K)_{x,s}`.

`isomorphism_of_assembly` applies `unramifiedIsomorphism_of_parts` with `V = A`, the
base-changed model lattices.

The abstract descent lemmas of the section `Abstract` follow the same argument as private lemmas
of `Langlands.Geometry.Building.KPMoyPrasadProductExistenceProof`. Those lemmas are private
there, so this module restates and proves them.

## Elaboration notes

Each of `isomorphism_of_comparison`, `isomorphism_of_family` and `isomorphism_of_assembly`
restates the body of the target statement, with the same `let`-bound families. The main theorem
splits `MoyPrasadAlternative` and closes each case with one of them.

The body as stored in `MinimalCongruentMoyPrasadUnramifiedIsomorphismStatement` contains
auxiliary proof constants (such as
`MinimalCongruentMoyPrasadUnramifiedIsomorphismStatement._proof_2`) where the restated body has
explicit proof terms. The elaborator needs several minutes per case to check that the two
bodies agree, most of it on the types of the homomorphisms `φK`. The main theorem therefore sets
`maxHeartbeats` to `12000000`. Closing the cases under `with_reducible` is slower.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732` (printed page = PDF page −
31): §13.5, the three conditions and Theorem 13.5.1 (p. 474), and its proof (pp. 475–476). Part
(1) of the theorem is the isomorphism `G(F)_{x,r}/G(F)_{x,s} → 𝔤(F)_{x,r}/𝔤(F)_{x,s}`. This
module proves it together with its counterpart over the maximal unramified extension and their
compatibility. In alternatives (1) and (2) the constructions are the product and integer-shift
homomorphisms of that proof. In alternative (3) this module assembles the homomorphism over
`K` from torus and root-block pieces and descends it to `F` by Galois invariance.
