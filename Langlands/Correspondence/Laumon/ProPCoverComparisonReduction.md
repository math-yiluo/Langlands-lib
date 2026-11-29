# The Artin–Schreier comparison of covers from the cohomological comparisons

`ArtinSchreierCoverComparisonReduction` is the implication from four propositions to
`ArtinSchreierCoverComparisonStatement` (Katz 1986, Proposition (1.4.2), p. 79), at the
universe `u` of the rings and schemes:

1. `AffineEtaleFundamentalGroupCohomologyStatement.{u}`, the `𝔽_p`-cohomology of connected affine
   schemes (Lemma (1.4.3));
2. `FreeProPComparisonStatement.{u + 1}`, the comparison of free pro-`p` groups ((2.3.7),
   (2.3.8.1), (2.3.8.2)). It is taken at universe `u + 1`, where the fundamental groups
   `Aut (fiber x)` of `u`-schemes live;
3. `AffineArtinSchreierCohomologyStatement.{u}`, the Artin–Schreier cohomology of affine schemes
   ((1.4.5));
4. `ArtinSchreierLaurentPolynomialStatement.{u}`, the comparison of the Artin–Schreier quotients
   of `R[T]` and `R((T⁻¹))` ((1.4.5)).

The first two are stated in `Langlands.Correspondence.Laumon.ProPCoverComparison`, the last two
in `Langlands.Correspondence.Laumon.ArtinSchreierComparison`. The theorem
`artinSchreierCoverComparison_of_comparisons` proves the implication. Its route is that of Katz
(1.4.4)–(1.4.5), pp. 79–80. The connectedness clauses are proved directly, without the four
propositions.

## Lemmas

- `bijective_comp_maximalProPQuotientMk`: by clause 2 of the free pro-`p` comparison, for a
  profinite group `G`, `χ ↦ χ ∘ (G → G(p))` is a bijection from the continuous
  `𝔽_p`-characters of `G(p)` to those of `G`. Existence in that clause gives surjectivity,
  uniqueness gives injectivity.
- `bijective_maximalProPQuotientMap_of_free`: let `ψ : G → H` be a continuous homomorphism of
  profinite groups whose maximal pro-`p` quotients are free pro-`p` groups. If precomposition with
  `ψ` is a bijection of continuous `𝔽_p`-characters, then `maximalProPQuotientMap p ψ _` is
  bijective. Restriction along the quotient maps turns precomposition with the induced map
  `G(p) → H(p)` into precomposition with `ψ`. These restrictions are bijective by the previous
  lemma, so precomposition with `G(p) → H(p)` is bijective. Clause 3 of the free pro-`p`
  comparison concludes.
- `bijective_constantZModPullback_artinSchreierLaurent`: assuming the third and fourth
  propositions, the pullback `constantZModPullback p f 1` along
  `f = Spec (artinSchreierLaurentHom R) : Spec R((T⁻¹)) → Spec R[T]` is bijective when
  `(p : R) = 0`. The Artin–Schreier class map of `B` is surjective with kernel `(F - 1)B`, so it
  induces an isomorphism `B/(F - 1)B ≅ H¹(Spec B, ℤ/p)` for `B = R[T]` and `B = R((T⁻¹))`
  (`QuotientAddGroup.quotientKerEquivOfSurjective`). By naturality of the class map these
  isomorphisms turn `constantZModPullback p f 1` into `artinSchreierQuotientMap`, which is
  bijective by the fourth proposition.
- `continuousCohomology_univ_eq`: Mathlib's `continuousCohomology.{u₁, u₂, u₃}` of a
  representation of `G : Type u₂` uses its third universe only through `max u₂ u₃`. So it is the
  same for `u₃ = 0` and `u₃ = u₂`, by `rfl` (checked with Lean's smart unfolding switched off,
  since the cochains are defined by recursion on the degree). The first proposition states its
  vanishing with `continuousCohomology.{0, u + 1, 0}`, while clause 1 of
  `FreeProPComparisonStatement.{u + 1}` takes `continuousCohomology.{0, u + 1, u + 1}`; the lemma
  passes from one to the other.
- `isFreeProPGroup_of_isAffine`: let `Z` be a connected affine scheme with `p = 0` in `Γ(Z, ⊤)`
  and `z` a geometric point. The first proposition gives `H²(π₁(Z, z), 𝔽_p) = 0`, so by clause 1
  of the free pro-`p` comparison the maximal pro-`p` quotient of `π₁(Z, z)` is a free pro-`p`
  group.

## Proof of the reduction

Let `p` be a prime and `R` a ring with `(p : R) = 0` and connected spectrum.

- `Spec R[T]` and `Spec R((T⁻¹))` are connected by
  `Langlands.RingTheory.Polynomial.connectedSpace_primeSpectrum` and
  `Langlands.RingTheory.LaurentSeries.connectedSpace_primeSpectrum`
  (`Langlands.RingTheory.ConnectedSpectrumLaurent`).
- Fix a geometric point `x` of `X = Spec R((T⁻¹))` and let `f` be as above. Both spectra are
  affine and `p` vanishes on them (`natCast_eq_zero_Γ_Spec`). So the maximal pro-`p` quotients
  of `π₁(X, x)` and `π₁(Spec R[T], f ∘ x)` are free pro-`p` groups (`isFreeProPGroup_of_isAffine`).
- `constantZModPullback p f 1` is bijective by
  `bijective_constantZModPullback_artinSchreierLaurent`. By `bijective_constantZModPullback_iff`
  of `Langlands.Correspondence.Laumon.TorsorPullbackCharacters`, precomposition with
  `pullbackPathHom f x` is then a bijection of continuous `𝔽_p`-characters.
- `bijective_maximalProPQuotientMap_of_free` shows that the map
  `maximalProPQuotientMap p (pullbackPathHom f x) _` of maximal pro-`p` quotients is bijective.
  It sends the class of `g` to the class of `pullbackPathHom f x g` by definition; this is clause
  1 of the target.
- The statements on covers are `bijective_pullback_map`, `hasPGroupMonodromy_pullback` and
  `exists_pullback_iso` of `Langlands.Correspondence.Laumon.ProPCoverEquivalence`, applied to
  this bijection.

## Source

Katz, *Local-to-global extensions of representations of fundamental groups*, Ann. Inst.
Fourier (Grenoble) 36 (1986), no. 4, 69–106: Proposition (1.4.2), Lemma (1.4.3) and (1.4.4)–(1.4.6), pp. 79–81,
with the review of free pro-`p` groups in (2.3.4)–(2.3.8), pp. 95–97. The implication between
the four Library propositions and the target is derived from this proof. The Library route
replaces Katz's appeal to Galois theory by `Langlands.Correspondence.Laumon.ProPCoverEquivalence`,
and his identification of `H¹` with characters by
`Langlands.Correspondence.Laumon.TorsorPullbackCharacters`.
