# Clozel's stable descent to the unitary group, supercuspidal at the divided place

The module `Langlands.Shimura.PEL.RightFrame.HarrisClozelUnitaryDescentSupercuspidalStatement`
defines the proposition `ClozelUnitaryDescentSupercuspidalStatement` in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`. It states it and does not prove it.

It is Clozel's Proposition 4.11 (Clozel 1991, printed p. 129), with the local component at the
place `w` supercuspidal, for the division datum of the
module `Langlands.Shimura.PEL.RightFrame.HarrisClozelStableDescentStatement`: an automorphic
representation `T` of the division group that is stable under the involution `x ↦ σ(x)⁻¹`
descends to an automorphic representation `T₀` of the unitary group `G₀`. At almost every
prime, `T₀` is unramified for the hyperspecial subgroup determined by the level and associated
by base change to the local components of `T`. At
the archimedean place it has nonzero `(𝔤, K₀,∞)`-cohomology with coefficients in Clozel's
coefficient system.

## Difference from `ClozelUnitaryDescentStatement`

`ClozelUnitaryDescentSupercuspidalStatement` differs from `ClozelUnitaryDescentStatement` (module
`Langlands.Shimura.PEL.RightFrame.HarrisClozelUnitaryDescentStatement`) only by the hypothesis
`(P.localComponent w).IsSupercuspidal`, which follows the hypothesis that every local component of
`P` is irreducible and admissible. The other binders, with their order and names, and the conclusion
are those of `ClozelUnitaryDescentStatement`. A proof of `ClozelUnitaryDescentStatement` therefore
proves `ClozelUnitaryDescentSupercuspidalStatement`, by ignoring the additional hypothesis.

`LocalRealization.IsSupercuspidal` (module `Langlands.Automorphic.SupercuspidalComponent`) asks that
the local realization be irreducible and admissible and that its canonical `p`-adic class lie in the
Jacquet-vanishing supercuspidal class space. Here it is asked of the component of `P` at the place
`w` of `F` above `v₀`, where the algebra is a division algebra and the component of `T` at `w`
corresponds to `P.localComponent w` under the local Jacquet–Langlands transfer
(`IsDivisionLocalTransfer`). Clozel's Proposition 4.11 does not assume it. The Library's
multiplicity one theorem for the Harris–Clozel summand,
`Langlands.Shimura.HarrisClozel.harrisClozelSupercuspidalMultiplicityOne` (module
`Langlands.Shimura.Unitary.HarrisClozelSupercuspidalMultiplicityOneProof`), takes a presentation
supercuspidal at a place where the algebra is divided as a hypothesis.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de GL(n)*, Publ. Math. IHÉS 73 (1991), source `clozel-1991-selfdual-galois`, SHA-256
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`; PDF page = printed page − 95.
  - §4 "Changement de base : comparaison globale", printed pp. 119–130: §4.1 "Instabilité"
    (pp. 119–120), §4.2 "La formule des traces pour U" (pp. 120–122), §4.3 "La formule des
    traces tordue pour `D^×`" (pp. 122–125) and §4.4 "Descente" (pp. 125–130), with (4.15)
    (p. 125), Lemma 4.6 (p. 126), Lemmas 4.7–4.9 (p. 127) and Lemma 4.10 (p. 128).
  - Printed p. 129 defines `ξ_v` at each real place. Proposition 4.11 gives an irreducible
    automorphic summand `τ` of `L²(U(F)\U(𝐀))` with unramified base change outside `S` and
    `ep(𝔤_v, K_v; τ_v ⊗ ξ_v) ≠ 0` at each real place. Its proof uses (4.17)–(4.21) on
    pp. 129–130.
  - The set `S` is defined on printed p. 126: the archimedean places, the finite places at which
    `U` is not an unramified group, and the finite places at which `τ_c` has no vector fixed by
    the hyperspecial subgroup.
- L. Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), source
  `clozel-1990-fundamental-lemma-stable-base-change`, SHA-256
  `05ca039ff13a9b502d218e542e582ff192d6d46ba34546623bef7d017f6800b8`; PDF page = printed
  page − 254. §1, printed p. 255: the base change homomorphism `b` of spherical Hecke algebras
  used in (4.21). Its comparison with the relation of this statement is in
  `UnitaryUnramifiedBaseChange.md`.

Clozel's totally real field `F`, CM field `F_c`, unitary group `U` over `F` and group `U(𝐀_c)`
(the units of the division algebra `D` over the adeles of `F_c`) are the Library's `E`, `F`,
the unitary group over `E` whose restriction of scalars to `ℚ` is
`G₀ = D.rationalUnitaryGroupScheme`, and `G(𝔸_F)` for the division group
`G = divisionGroup (E := F) (A := A)`. Clozel's `τ_c` is the representation `T` of the
statement, and his `τ` is `T₀`.

## Variables

The module uses the variables of
`Langlands.Shimura.PEL.RightFrame.HarrisClozelStableDescentStatement` that do not concern the
Shimura varieties, in the same order: the totally real field `E`, the CM field `F`, quadratic
over `E`, the algebra `A` over `F`, the datum `D : CentralSimpleUnitaryData E F A (r + 1)`, the
imaginary quadratic field `L` with `τ₀ : L → ℂ`, Harris's charts
`C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) (harrisCMSection E (algebraMap L F) τ₀)`
and `Module.Finite ℚ A`. Write `n = r + 1`, `σ = D.rationalInvolution` (the similitude group)
and `G₀ = D.rationalUnitaryGroupScheme`.

## The statement

### Hypotheses

`ClozelUnitaryDescentSupercuspidalStatement D C` takes as binders exactly the hypotheses of
`ClozelStableDescentOccurrenceSupercuspidalStatement` that do not concern the tower, in the same
order and with the same types, and then a hypothesis on `G₀`:

1. instance arguments `CompactSpace (AdeleQuotient F)`, an `E`-algebra structure on the adeles of
   `F` and `IsScalarTower E F (Adeles F)` (the last two are used by the involution
   `x ↦ σ(x)⁻¹` on `G(𝔸_F)`);
2. `D.IsDivision`; `3 ≤ n` or `E` has a real place other than `C.distinguished`; `v₀` is a
   finite place of `E` split in `F` (`IsSplitPlace`), the algebra is a division algebra at the
   places of `F` above `v₀` (`IsDivisionAbove`), and `D` is quasi-split at every other finite
   place of `E` (`IsQuasiSplitAt`). This is the one-division-place setup of §3.1, p. 106,
   with the rank condition from `ClozelStableDescentOccurrenceSupercuspidalStatement`;
3. `S` is a cuspidal realization of `GL_n` over `F` with a presentation
   `P : CuspidalSpectralPresentation.{0, 0} S`; `w` is a finite place of `F` above `v₀`; the class
   of `S` has regular highest weight (`HasRegularHighestWeight`) and is conjugate self-dual;
   every local component `P.localComponent p` is irreducible and admissible; the local component
   `P.localComponent w` is supercuspidal (`LocalRealization.IsSupercuspidal`);
4. `χ` is a unitary character of the idele class group of `F`, the central character of
   `S.realization`, and `b` is a unitary form on `S.realization` that computes the band inner
   product; they define the Hilbert completion
   `OperatorDeterminantSlice.adelicCompletion S χ hχ hSχ b hb` of `S`;
5. `hCST : CentralSplitTorusCharacterStatement.{0}` and `hG : IsConnectedReductive G`, and `T` is a
   closed irreducible subrepresentation (`IsClosedIrreducible`) of the right regular
   representation `canonicalL2RightAction F G hCST hG` on `L²([G])`, where `[G]` is the canonical
   split-centre quotient of `G(𝔸_F)` from `AdelicRestrictionSplitCentreCanonical`, such that
   - at every finite place `p` of `F`, an irreducible admissible representation `τ_p` of
     `G(F_p)` embeds into the restriction of `T` to `G(F_p)`; at `p = w` and at its conjugate
     `w̄ = Harris.conjPlace F w` it corresponds to `P.localComponent p` under the local
     Jacquet–Langlands transfer (`IsDivisionLocalTransfer`), and at every other `p` it is
     `P.localComponent p` in matrix charts (`IsSplitLocalTransfer`);
   - at the archimedean places `T` contains isometrically a closed irreducible subrepresentation
     of the archimedean part of the completion of `S` (`IsInfiniteTransfer`);
   - `T` is stable under the involution (`IsInvolutionStable D`);
6. `hG₀ : IsConnectedReductive G₀`, used to form the right regular representation
   `canonicalL2RightAction ℚ G₀ hCST hG₀` of `G₀(𝔸)` on `L²([G₀])`. The centre of `G₀` is
   the restriction of scalars of the CM norm-one torus, so `[G₀] = G₀(ℚ)\G₀(𝔸)`.

Item 5 is the output of the global Jacquet–Langlands transfer of `S` and of the stability under
the involution (the modules `HarrisClozelSupercuspidalGlobalJLStatement` and
`HarrisClozelInvolutionStabilityStatement`), as in
`ClozelStableDescentOccurrenceSupercuspidalStatement`.

### Conclusion

There is a closed irreducible subrepresentation `T₀` of `canonicalL2RightAction ℚ G₀ hCST hG₀`
(`IsClosedIrreducible T₀`) with the following two properties.

**(i) Finite places.** For every compact open subgroup `Kf : CompactOpenLevel σ.FiniteAdelicPoints`
of the finite adelic points of the similitude group there is a finite set `S₀ : Finset ℕ` with
the following property. Let `p ∉ S₀` be a prime at which `F` is unramified
(`KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p) F`), and let
`ch : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n` be a standard
unramified chart at `p` whose level is the `p`-component of `Kf`. That is, under the splitting
`σ.finiteAdelicPointsSplit p` of the finite adelic points into the points at `p` and the
prime-to-`p` points, `Kf` is the product of the preimage of `ch.level` (evaluation at the place
`rationalPrimePlace p`, `σ.dividingLocalMap p`) and a subgroup `Kaway` of the prime-to-`p`
points. Then there is an irreducible admissible representation `τ_p` of
`G₀(ℚ_p) = PlaceGroupPoints ℚ G₀ (.inr (rationalPrimePlace p))` on a space `Y` with

- an injective intertwining map from `τ_p` to the restriction of `T₀` to `G₀(ℚ_p)` along
  `AdelicGroupPoints.ofPlace`, and
- `CentralSimpleUnitaryData.IsUnramifiedBaseChange ch τ_p (fun u => P.localComponent u.1)`,
  where `u` runs over the places of `F` above `p` (module `UnitaryUnramifiedBaseChange`):
  `τ_p` has a nonzero vector fixed by the hyperspecial subgroup `unitaryLevel ch` of `G₀(ℚ_p)`
  and is a subquotient of the principal series of an unramified character `ξ` of the diagonal
  torus of the chart, and every `P.localComponent u` has the spherical Hecke spectrum given by
  `ξ` through the base change norm `N_u`.

**(ii) Archimedean place.** Let `wt : EmbeddingIndex F → Fin n → ℤ` be strictly decreasing at
every embedding index, and let `χInf` be an infinitesimal character of `S.realization` whose
highest weight is `wt` (`ArchimedeanGL.IsHighestWeightCharacter`). These are the data of
`HasRegularHighestWeight` for `S.realization`. Let `W` be a complex vector space with a
representation `ξK` of the matrix model
`σ_ℝ.unitary = U(n - 1, 1) × ∏_{τ ≠ C.distinguished} U(n)` of `G₀(ℝ)`, for
`σ_ℝ = harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished`, and a representation `ξ` of its
complexified Lie algebra `HarrisUnitaryLieAlgebra n (E →+* ℝ) = ∏_τ 𝔤𝔩_n(ℂ)`, such that
`C.IsClozelCoefficient wt ξK ξ` (module `UnitaryArchimedeanCoefficient`): `W` is
finite-dimensional, `ξ` is irreducible of highest weight `τ ↦ -w₀ wt_{Φ τ}` and is the
differential of `ξK`. Then there are a complex vector space `V`, a representation `ρ` of
`K₀,∞ = harrisUnitaryK n (E →+* ℝ) C.distinguished` on `V`, a representation `π` of
`∏_τ 𝔤𝔩_n(ℂ)` on `V` and a linear map `emb : V → L²(G₀(ℚ)\G₀(𝔸))` such that

- `(ρ, π)` is a `(𝔤, K₀,∞)`-module for the pair `harrisUnitaryPair n (E →+* ℝ) C.distinguished`
  (`HarishChandraPair.IsGKModule`), and it is irreducible
  (`Langlands.Archimedean.IsIrreducibleGKModule`);
- `D.IsUnitaryArchimedeanEmbedding C hCST hG₀ T₀ ρ π emb` (module
  `HarrisUnitaryArchimedeanPair`): `emb` is injective with image in `T₀`, intertwines `ρ` with
  the action of `K₀,∞ ⊂ G₀(ℝ)` on `L²`, and differentiates the action of `G₀(ℝ)` on its image
  along tangent curves into `π`;
- `H^i(𝔤, K₀,∞; V ⊗ W)` is nonzero for some `i`
  (`Nontrivial (harrisUnitaryTensorCohomology ρ π ξK ξ i)`).

## Relation to Clozel's statement

**The set `S₀` and the hyperspecial subgroups.** Clozel fixes, at the places `v ∉ S`, the
hyperspecial subgroups `U(𝒪_v)` of `U(F_v)` and `U(𝒪_{c,w})` of `U(F_{c,w})` of an integral
structure (pp. 129–130). His `τ_v` is unramified for `U(𝒪_v)`, and `b` in (4.21) is the base
change map for these subgroups. For `n` even and `v` inert in `F_c`, the unitary group `U(F_v)`
has two conjugacy classes of hyperspecial subgroups, exchanged by similitudes whose multiplier
has odd valuation. Conjugating a standard chart by such a similitude gives a standard chart
whose `unitaryLevel` lies in the other class (`UnitaryUnramifiedBaseChange.md`, "Which
hyperspecial subgroup"). The fixed-vector condition can distinguish these classes. For
example, the two constituents of the `SL_2(ℚ_p)` principal series induced from the unramified
quadratic character are spherical for different hyperspecial classes. Quantifying over all
charts at a prime would therefore require simultaneous sphericality for both classes, while
Clozel's trace comparison concerns the class fixed by his integral structure.

The statement therefore ties the charts to a level, as `IsClozelSimilitudeTransfer` does in
`HarrisClozelSimilitudeTransferStatement`. Clozel's argument gives this form. Fix a model of the
similitude group over `ℤ[1/N]` for some `N`. A compact open subgroup `Kf` of `σ(𝔸_f)` is, at
almost every prime `p`, the product of its `p`-component and its prime-to-`p` part, and its
`p`-component is the group of `ℤ_p`-points of the model. At almost every prime, the
intersection of these `ℤ_p`-points with `G₀(ℚ_p)` is the product over `v | p` of Clozel's
`U(𝒪_v)`, since two integral structures agree at almost every prime. Let `S₀` contain the
primes below Clozel's set `S`, the primes at which `Kf` is not of this form and the primes at
which the two integral structures differ. If `p ∉ S₀` and `ch.level` is the `p`-component of
`Kf`, then `unitaryLevel ch`, the preimage of `ch.level` in `G₀(ℚ_p)`, is the product of the
`U(𝒪_v)`. Clozel's (i) then gives `IsUnramifiedBaseChange ch τ_p`, with `τ_p = ⊗_{v | p} τ_v`.
One choice of `T₀` works across all levels, with `S₀` chosen for each `Kf`. The similitude
transfer uses this conclusion at the charts of its level `U`.

**The representations of `GL_n`.** Clozel's (i) compares `τ_v` with `(τ_c)_v`, the components
of `T` at the places of `F` above `v`. Include the rational prime below `v₀` in `S₀`. For
`p ∉ S₀`, every place `u` of `F` over `p` is then distinct from `w` and `w̄`. The split local
transfer hypothesis identifies the component of `T` at `u` with `P.localComponent u` in
matrix charts. `IsUnramifiedBaseChange` asks that each `P.localComponent u` have the
spherical Hecke spectrum determined by `τ_p`. This is the comparison of the actions of the
spherical Hecke algebras on the unramified vectors through `b`, as in (4.21) and the end of the
proof on p. 130. `UnitaryUnramifiedBaseChange.md` relates it to the normalized principal series
and to Clozel 1990.

**The archimedean coefficient.** Clozel defines `ξ_v` (p. 129) by applying §§3.3–3.4 to the
unitary packet associated by base change with the components `τ_{c,w}` for `w | v`. By the infinite transfer hypothesis the
archimedean component of `T` has the infinitesimal character of `S`, whose highest weight is
`wt`. So `ξ(wt)` is Clozel's `⊗_{v | ∞} ξ_v`. The coefficient system of
`UnitaryArchimedeanCoefficient` is the contragredient of the representation with the
infinitesimal character of the packet, and `UnitaryArchimedeanCoefficient.md` explains why
(Wigner's lemma, Clozel p. 116; Vogan–Zuckerman 1984, Theorem 5.5).

Statement (ii) quantifies over all `wt`, `χInf` and `(W, ξK, ξ)` satisfying its hypotheses.
Hypothesis 3 supplies a `wt`. Its uniqueness follows from Harish-Chandra's description of
infinitesimal characters: at each embedding index the character determines `wt + ρ` up to
the Weyl group, and strict decrease of `wt` makes `wt + ρ` strictly decreasing. The
highest-weight comparison in `UnitaryArchimedeanCoefficient.md` ("Uniqueness and existence")
explains why a coefficient system exists and why two choices give isomorphic cohomology.
These classical comparisons justify the universal form.

**Cohomology of the product.** Clozel states (ii) at each real place `v` of `E`, with the
Euler–Poincaré characteristic `ep(𝔤_v, K_v; τ_v ⊗ ξ_v)`. The statement asks for one nonzero
cohomology group of the product `G₀(ℝ) = ∏_{v | ∞} U(E_v)`, with `K₀,∞ = ∏_v K_v`. The
`(𝔤, K₀,∞)`-module of `T₀` is the tensor product of the `(𝔤_v, K_v)`-modules `τ_v`. The Künneth
formula for relative Lie algebra cohomology gives
`H^*(𝔤, K₀,∞; ⊗_v (τ_v ⊗ ξ_v)) ≅ ⊗_v H^*(𝔤_v, K_v; τ_v ⊗ ξ_v)`, so the Euler–Poincaré
characteristic is multiplicative. Clozel's (ii) at every `v` therefore gives a nonzero Euler–Poincaré
characteristic of the product, and hence a nonzero `H^i` for some `i`. The `(𝔤, K₀,∞)`-module
`(ρ, π)` is the module of smooth `K₀,∞`-finite vectors of the archimedean factor of `T₀`,
mapped into `T₀` by tensoring with a fixed nonzero vector of its finite part.

## Clozel's proof

Clozel's proof compares the twisted trace formula of
`U(𝐀_c) = D^×(𝐀_{F_c})` with the automorphism `θ(x) = (x^*)⁻¹` and the trace formula of `U`.

1. **The trace formula of `U`** (§4.2, pp. 120–122). The regular elliptic term (4.3) of the trace
   formula (4.2) of `U` is stabilized as (4.4)–(4.5) by Kottwitz's argument. By Lemma 4.1 the
   group governing this stabilization is trivial, and `U` satisfies the Hasse principle by
   Lemma 4.2.
2. **The twisted trace formula of `D^×`** (§4.1 and §4.3, pp. 119–125). The regular term (4.7)
   of the twisted trace formula (4.6) is rewritten as (4.9). The twisted analogue of the group
   of Lemma 4.1 is `ℤ/2ℤ` (Lemma 4.3), so (4.9) has a stable part and an unstable part.
   Lemma 4.5 shows that the unstable part vanishes when the function at an infinite place is a
   twisted Euler–Poincaré function (using Lemma 3.10). This gives (4.13)–(4.14).
3. **Associated functions** (§4.4, pp. 125–128). Functions `φ = ⊗ φ_v` on `U(𝐀_c)` and
   `f = ⊗ f_v` on `U(𝐀)` are associated when their stable orbital integrals match by the norm
   map (4.15). Lemma 4.6 (p. 126): if `φ_v` and `f_v` are associated at every place, the
   archimedean components of `φ` are twisted Euler–Poincaré functions and at one place the
   orbital integrals vanish off the regular elliptic set, then
   `trace(R(φ) I_θ) = ½ trace r(f)`. Associated functions are constructed place by place: at
   `v ∉ S`, `φ_v` in the spherical Hecke algebra and `f_v = b φ_v` (the fundamental lemma);
   at `v | ∞`, twisted Euler–Poincaré functions and the associated Euler–Poincaré function of
   `U(F_v)` (Lemma 3.10); at split finite `v ∈ S`, `f_v = φ_{w'} ∗ φ_{w''}`; at inert finite
   `v ∈ S`, functions supported on regular elements. Lemmas 4.7–4.9 (p. 127) describe
   `θ`-centralizers and the twisted orbital integrals near a `θ`-regular element, and
   Lemma 4.10 (p. 128) gives, for `φ` supported near a `θ`-regular element whose norm comes from
   `U`, an associated `f`.
4. **The proof of Proposition 4.11** (pp. 129–130). With `φ_{v₀}` and `f_{v₀}` supported on the
   regular elliptic set, Lemma 4.6 gives (4.17). The left side is the sum (4.18) over
   `θ`-stable representations `η` occurring in the `L²`. The infinitesimal characters are fixed
   by the twisted pseudo-coefficients at `v | ∞` (§3.2), so for fixed ramification the sum is
   finite. Varying `φ^S` in the spherical Hecke algebra gives (4.19), with characters of the
   Hecke algebra that are distinct by strong multiplicity one for `D^×` (§3.1). The right side
   is (4.20), and `f_v = b φ_v` for `v ∉ S` turns it into (4.21). The term of `τ_c` in (4.19)
   is nonzero: at `w | ∞` because `φ_w` is a twisted coefficient of the `θ`-discrete
   representation `τ_{c,w}` (§3.2, §4.3), and at the finite places of `S` by a choice of `φ_w`
   with regular support (Lemma 4.10), since the twisted character of `τ_{c,v}` is nonzero on
   the regular set. Comparing (4.17), (4.19) and (4.21), some irreducible subrepresentation `τ`
   of `r`, unramified outside `S`, has `trace τ_S(f_S) ≠ 0` and Hecke eigenvalues
   `bφ_v^∨(t_{τ,v}) = ∏_{w | v} φ_w^∨(t_{τ_c,w})`. The second condition is (i). The first
   condition at the archimedean places is (ii), because `f_v` is an Euler–Poincaré function for
   `v | ∞`.

## Design

- The statement names the objects of the definitions modules `UnitaryLocalPoints`,
  `UnitaryUnramifiedBaseChange`, `UnitaryArchimedeanCoefficient` and
  `HarrisUnitaryArchimedeanPair`, and the `(𝔤, K)`-layer `HarishChandraPair` and `GKModule`.
- The hypotheses are copied verbatim from `ClozelStableDescentOccurrenceSupercuspidalStatement`,
  so a proof of
  that statement can apply this one to the same data.
- (i) is stated with an injective intertwining map into the restriction of `T₀`, as the local
  transfer hypotheses on `T` are.
- The local and global representation spaces live in `Type` (`ModuleCat.{0} ℂ`, `V`, `W`).
