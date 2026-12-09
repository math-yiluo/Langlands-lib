# Part (a) of Theorem II.2.5 of Kazhdan and Patterson from local inputs

This module proves part (a) of Theorem II.2.5 of Kazhdan and Patterson, *Metaplectic forms*
(Publ. Math. IHÉS 59, 1984, p. 122; proof of part (a) pp. 122–126), in a conditional form. It
assumes two Library statements and one local input as hypotheses, and it does not prove them:

- `KPThetaFiniteComponentProperties`: at a finite place `v`, the span of the residues `θ f`,
  `f ∈ 𝓕₀(ω)`, is isotypic of type `V₀(ω_v)` for right translation through the local embedding
  `j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`.
- `KPExceptionalResidueProperties`: the residues `θ f` are smooth metaplectic forms
  (`IsKPSmoothMetaplecticForm`), so in particular they are continuous for the adelic topology and
  invariant on the left under the lift `σ` of the rational points.
- `KPFinitePlaceIrreducibleRealization`, defined here: a realization of `V₀(ω_v)` with irreducible
  image (source Theorem I.2.9 a), p. 72).

The conclusion is the conclusion of part (a) of `KPThetaWhittakerCriteriaProperties`.

The proof also uses `KPWhittakerCuspidalPieceStatement`, which the Library proves as
`kpWhittakerCuspidalPiece` (module `KPWhittakerCuspidalPieceProof`), so it is not a hypothesis: a
genuine representation of a local cover with a nonzero Whittaker functional has a nonzero subspace
`W`, stable under the preimage of the mirabolic subgroup, and contained, for each proper two-block
shape, in the span of the differences `ρ u w - w` with `w ∈ W` and `u` in the lifted radical of
that shape (the source's cuspidal piece `V_{d-1}`, p. 123).

## Two auxiliary results

- `submodule_eq_top_of_isIrreducible`: for an irreducible representation `π` of a monoid on a
  complex vector space, a nonzero subspace stable under `π` is the whole space. The subspace is
  made a `Subrepresentation`; by irreducibility it is `⊥` or `⊤`, and it is not `⊥`.
- `exists_adicAbv_natCast_eq_one`: a number field `K` has a finite place `v` with `|n|_v = 1`, for
  every `n ≠ 0`. All but finitely many places lie in `kpNumberFieldTamePlaces n`
  (`eventually_kpNumberFieldTamePlaces`), and `K` has infinitely many finite places
  (`numberField_finitePlaces_infinite`), so some finite place is tame; at a tame finite place
  `|n|_v = 1` by the definition of `kpNumberFieldTamePlaces`.

## The local input

`KPFinitePlaceIrreducibleRealization hζ c hc ρ hJ s hs ε hε ω v`, for a finite place `v` and a
quasicharacter `ω` of `kpPowerCenterPreimage D₀ c` (with
`D₀ = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`), says that there are

- local splitting data `Dv` for the projection of the local cover
  `σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ` whose topology makes
  `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` a homeomorphism;
- inducing data `P : KPPrincipalSeriesCharacter σ_v Dv (kpFinitePlaceCoefficientCharacter hζ v ε hε)`
  whose central character agrees with `ω` through `j_v` at every central element of the Levi
  preimage that `j_v` sends into `kpPowerCenterPreimage D₀ c`;
- a lift `g` of the longest permutation matrix, a Haar measure `μ` on the intertwining subgroup
  `kpIntertwiningSubgroup σ_v Dv _ g`, and an intertwiner
  `I : KPPrincipalSeriesIntertwiner _ P (P.weylTwist hg)` given by the standard intertwining
  integral (`HasKPIntertwiningIntegral`),

such that the representation on the image `kpPrincipalSeriesIntertwinerImage _ I` is irreducible.
These are the data over which `KPFinitePlaceWhittakerRankSatisfies` and
`KPThetaFiniteComponentProperties` quantify, together with irreducibility of the image of the
intertwining operator. The irreducibility follows the source, Theorem I.2.9 a) (p. 72): for an
exceptional character `ω'`, `V₀(ω') = Im(I_{w₀})` is the unique irreducible subrepresentation of
`V(w₀ω')`.

## The main theorem

`exists_borelWhittakerCoefficient_ne_zero_of_irreducibleRealization`. The setting is the one of
`KPThetaWhittakerCriteriaProperties`: a number field `K` containing a primitive `n`-th root of
unity (`hζ`), the cover of `GL_{r+1}(𝔸_K)` built from the Kazhdan–Patterson data
`c, hc, ρ, hJ, s, hs`, topologies on the local covers making them topological groups, a faithful
character `ε` of the roots of unity (`hε`), a compact adele quotient, the hypotheses `hOpen` and
`hπ` on the local covers, a lift `σ` of the rational points with `hσ`, and the fact `hA` that the
roots of unity have exponent `n`. The hypotheses are

- `hfin : KPThetaFiniteComponentProperties …` and `hres : KPExceptionalResidueProperties …`;
- `ω`, `l`, `hω`, `hl`, `hωe`, `χ`, `hχ`, `Λ`, `hΛ`, `Eis`, `U`, `hEis`, `hmero`, `θ`, `hθ` as in
  `KPThetaWhittakerCriteriaProperties`: an exceptional quasicharacter `ω` with real exponent `l`,
  root characters with completed L-functions, the continued Eisenstein series, and a residue `θ`
  of it on `𝓕₀(ω) = kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω`;
- `hreal`: `KPFinitePlaceIrreducibleRealization … ω v` at every finite place `v` with `|n|_v = 1`;
- `hWh`: the hypothesis of part (a), `KPFinitePlaceWhittakerRankSatisfies … ω v (0 < ·)` at every
  finite place `v` with `|n|_v = 1`;
- a continuous character `ψ` of `𝔸_K`, trivial on `K` (`hψK`) and nontrivial (`hψ1`).

The conclusion is that some `f₀ ∈ 𝓕₀(ω)` has
`borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ (θ f₀) ≠ 0`,
for the adelic topology `(D₀).adelicTopology`. This is the conclusion of part (a) of
`KPThetaWhittakerCriteriaProperties`, whose `hA` is a particular proof of the same proposition.

Only one place is used: `hreal` and `hWh` are applied at a single finite place `v` with
`|n|_v = 1`. The source's argument is semilocal (pp. 123–126): it works over a finite set `S` of
places containing the archimedean places and at least one nonarchimedean place, with the tensor
product of the local cuspidal pieces over `S`. The proof here replaces it by an argument at the one
place `v`, with a density theorem at one completion (module `AdelicPlaceDensity`) in place of the
density of `Γ_S^* P̃_S Z̃_S⁰` in `G̃_S`.

## Proof

1. `exists_adicAbv_natCast_eq_one` gives a finite place `v` with `|n|_v = 1`, and `hreal v` gives
   the realization data `Dv, P, g, μ, I` with irreducible image. A unitary additive character `ψ_v`
   of the completion at `v` exists by `HarmonicAnalysis.nonempty_unitaryAdditiveCharacter`.
2. `hWh` at `v`, these data and `ψ_v` say that the space of Whittaker functionals on the image of
   `I` has positive rank; by `Submodule.rank_eq_zero` it is not the zero subspace.
3. The theorem `kpWhittakerCuspidalPiece`, which proves `KPWhittakerCuspidalPieceStatement`,
   applied to the representation on the image of `I`, gives a cuspidal piece
   `KPWhittakerCuspidalPiece`.
4. `hfin` at `v` with the same data gives that the span of the residues `θ f`, `f ∈ 𝓕₀(ω)`, is
   isotypic of type the image of `I` for right translation through `j_v`
   (`IsRightTranslationIsotypic`).
5. The second component of `hres` gives, for each `f ∈ 𝓕₀(ω)`, that `θ f` is a smooth metaplectic
   form; its components give continuity of `θ f` for the adelic topology and left invariance
   under `σ`.
6. `exists_borelWhittakerCoefficient_ne_zero_of_isRightTranslationIsotypic` (module
   `KPLocalCuspidalWhittakerNonvanishing`) applies with the irreducibility of the image in the
   form of `submodule_eq_top_of_isIrreducible`, the cuspidal piece, the set `𝓕₀(ω)`, continuity,
   invariance and isotypy, and gives `f ∈ 𝓕₀(ω)` with a nonzero Whittaker coefficient of `θ f`.

The steps that use the realization data are elaborated with reducible transparency
(`with_reducible`). The type `KPPrincipalSeriesIntertwiner …` is an abbreviation, and its
occurrences produced by different declarations differ only in auxiliary proof constants inside
the field instance of the completion at `v`. At default transparency the unifier, comparing them,
unfolds definitions until it exceeds the maximal recursion depth; at reducible transparency the
comparison succeeds. Continuity and invariance are stated as separate facts before these steps, since
`IsKPSmoothMetaplecticForm` and `IsRationalInvariant` are definitions that reducible transparency
does not unfold. The theorem is checked with `maxHeartbeats 400000`.
