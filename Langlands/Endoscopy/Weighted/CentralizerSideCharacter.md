# Fixed characters of the Levi factor from characters of a dynamic centralizer

Module `Langlands.Endoscopy.Weighted.CentralizerSideCharacter`.

## Setting

Let `F` be a nonarchimedean local field and `i : A₀ → G` a split torus with a root realization
`Rr : RootRealization i R`, so that every cocharacter `ν` of `A₀` has a vector `Rr.vector ν` in
the Euclidean space `E`. Let `V : LeviTorus Rr m δ.hom θV` be a Levi torus of the Levi factor
`m : M → G`. It consists of a split torus `A` with `f : A → A₀` and `fM : A → M`, where
`fM ≫ m = f ≫ i`, `δ` fixes `f ≫ i`, and `M` represents the centralizer `Z_G(A)`. Let
`D : TwistedHeightData B U M R (Rr.subtorusSpace V.f)` be height data whose automorphism `D.θ`
of `M(F)` is induced by an endomorphism `δM` of `M` with `m ≫ δ = δM ≫ m`. Assume its pairing
`D.pair` is realized through `fM` (`Rr.RealizesPairing V.f V.fM D.pair`). That is, a fixed
character `χ` of `M` pairs with the vector of a cocharacter `ν` of `A` as the integer pairing of
`χ ∘ fM` with `ν`.

Fix a cocharacter `ν₀` of `A` and put `μ = ν₀ ≫ f ≫ i`. Let `iZ : Z → G` represent the dynamic
centralizer `Z_G(μ)`, and let `s : A₀ → Z` satisfy `s ≫ iZ = i`.

## Main statement

`TwistedHeightData.exists_fixedCharacter_pair_eq_inner`. Let `ψ` be a character of `Z` with
`eZ ≫ ψ = ψ` for every endomorphism `eZ` of `Z` such that `eZ ≫ iZ = iZ ≫ δ`. Then:

- there is `φ : M → Z` with `φ ≫ iZ = m`;
- the restriction `χ = ψ ∘ φ` (`characterRestrict φ ψ`) is a `D.θ`-fixed character of `M`;
- suppose `d ∈ E` computes the restriction of `ψ` to `A₀`, that is,
  `⟪d, Rr.vector ν⟫ = ⟨ψ ∘ s, ν⟩` for every cocharacter `ν` of `A₀`. Then
  `D.pair χ H = ⟪d, H⟫` for every `H` in the subtorus space `Rr.subtorusSpace V.f`.

In the positivity argument for the negative Iwasawa heights (Arthur 1976, Lemma 3.6;
Waldspurger 2009, §4.3), `ψ` is the determinant of `Z(μ)` acting on the Lie algebra of the
unipotent radical, or one of its weight-fibre characters. These characters are fixed by the
endomorphisms over `δ` (`Dynamic.centralizerDeterminantCharacter_invariant`,
`Dynamic.weightFibreCharacter_invariant`). The theorem turns such a character into a fixed
character of the Levi factor whose height pairing is an inner product in `E`.

## Proof

1. **The factorization `φ`.** `M` represents `Z_G(A)`
   (`LeviTorus.centralizer`), and points centralizing the torus `f ≫ i` centralize its
   cocharacter `μ = ν₀ ≫ (f ≫ i)` (`torusCentralizer_le_dynamicCentralizer`). So the points of
   `m` lie in `Z_G(μ)`, and `φ` is the factorization of `m` through `iZ`
   (`SubgroupFunctor.IsRepresentedBy.liftOfLE`).
2. **The endomorphism `eZ`.** `δ` fixes `f ≫ i` (`LeviTorus.fixed`), hence fixes `μ`. By
   `Dynamic.range_comp_le_centralizer_of_fixed`, the points of `iZ ≫ δ` lie in `Z_G(μ)`. Let `eZ`
   be the factorization of `iZ ≫ δ` through `iZ`. Composing with the monomorphism `iZ`
   (`SubgroupFunctor.IsRepresentedBy.hom_ext`) gives `δM ≫ φ = φ ≫ eZ`, since both sides
   compose to `m ≫ δ = δM ≫ m`.
3. **`χ` is fixed.** Restricting `χ = ψ ∘ φ` along `δM` gives `ψ ∘ eZ ∘ φ = ψ ∘ φ`, by step 2 and
   the hypothesis on `ψ`. Since `D.θ` is `rationalPoints.map δM`,
   `rationalCharacterEval_characterRestrict` shows that `χ` takes the same value at `θ(x)` and
   at `x`.
4. **The pairing.** Composing with `iZ` gives `fM ≫ φ = f ≫ s`, because both sides compose to
   `fM ≫ m = f ≫ i = f ≫ s ≫ iZ` (`LeviTorus.inLevi`). So `χ ∘ fM = (ψ ∘ s) ∘ f`. Then
   `latticePairing_apply` gives `⟨χ ∘ fM, ν⟩ = ⟨ψ ∘ s, ν ≫ f⟩` for every cocharacter `ν` of `A`.
   Together with the realized pairing and the hypothesis on `d`, this gives
   `D.pair χ (Rr.vector (ν ≫ f)) = ⟪d, Rr.vector (ν ≫ f)⟫`. The vectors `Rr.vector (ν ≫ f)` span
   the subtorus space, and both sides are linear in `H`. So the identity extends to the whole
   space by `Submodule.span_induction`.
