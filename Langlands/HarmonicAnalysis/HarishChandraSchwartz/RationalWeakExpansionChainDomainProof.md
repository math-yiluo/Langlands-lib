# The four integrals of the test-vector chain converge on a nonempty open set (proof)

Lean module: `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionChainDomainProof`,
namespace `Langlands.HarishChandraSchwartz.WeakExpansion`.

## Purpose and status

The module `RationalWeakExpansionChainDomain` defines `chainDomain` and states
`ChainDomainInteriorNonemptyStatement`. Fix admissible unitarizable smooth representations `A`, `A'` of
`Z_G(θ_s)(F)` and a compact open subgroup `K` with `G(F) = (s·P)(F) K` and `G(F) = P_s(F) K`.
The statement says that the set `chainDomain … K hK A A'` has nonempty interior. This is the
set of unramified parameters `w` such that `J_{P_s|s·P}` converges fully on `A ⊗ w`, and
`J_{P̃_s|s·P}`, `J_{s·P|P_s}` and `J_{P̃_s|P_s}` converge fully on `A' ⊗ w⁻¹`.

- **Theorem `chainDomainInteriorNonempty`** proves
  `ChainDomainInteriorNonemptyStatement hG hi hν I I' hζ hζ' n hn K hK` for all its data: the
  same binders and universes, and no further hypotheses.
- Its axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Notation

As in `RationalWeakExpansionChainDomain`: `θ_s = θs` is `conjugatedCocharacter i ζ n` composed
with `i`, and `ψ₊ = ψpos`, `ψ₋ = ψneg` are `auxiliaryCocharacter i (±ζ') (conjugatedCocharacter i ζ n)`
composed with `i`. Their dynamic parabolics are `s·P`, `P_s` and `P̃_s`, and all three have the
centralizer of `θ_s` (`centralizer_auxiliary`). A *presentation* is a
`DynamicCommonLeviPresentations.ParabolicData θs ψ Ts a`. It consists of a parabolic, a Levi and a
radical map for `P(ψ)` on a split component `a : T_s → Z_G(θ_s)`, together with a root
presentation `r` (a maximal split torus `r.data.i`, a generic cocharacter, a set of simple roots,
and a factor `r.data.f : T_s → r.data.T` of the split component through the torus).

## The difficulty

`exists_threshold_mem_pairFullDomainRegion_of_data` (module `ActualCommonLeviUnitaryThreshold`)
gives, for presentations `d₁` of the source and `d₂` of the target of one integral, a threshold
`R` such that the strict region `parabolicUnramifiedIntertwiningRegion d₁.r B … R` lies in the full
convergence domain. Here `B` is the Weyl-induced form `weylInducedCharacterForm … d₁.r.data.f d₁.r.data.i`
of the *source* presentation. Integrals 1 and 2 have source `s·P`, integrals 3 and 4 have source
`P_s`. To find one real point satisfying the four threshold conditions, the four regions must be
read in one bilinear form. The proof arranges this by presenting `P_s` on the maximal split torus
and split-component factor of the presentation of `s·P`.

## The proof

### Presentations on a prescribed torus (section `Presentation`)

- `exists_isCompatible_on_torus`: let `d₀`, `d` be presentations of `P(ψ₀)` and `P(ψ)` on one
  split component `a` of `Z_G(χ)`, with `Z_G(ψ) = Z_G(χ)`, and let `ξ` be a cocharacter of the
  torus of `d₀` with `ξ ∘ i₀ = ψ`. Then the parabolic and Levi maps of `d` have a compatible
  root presentation with the torus `i₀` and the factor `f₀` of `d₀`.
  `exists_generic_standardFace_realizing` (with `relativeRootNegation`) gives a generic
  cocharacter `ν₀` of `i₀` whose minimal parabolic lies in `P(ξ ∘ i₀) = P(ψ)` and for which
  `P(ψ)` and `Z_G(ψ)` are the standard parabolic and Levi of the face `simpleRootFace i₀ ν₀ ξ`.
  Minimality of the generic parabolic is `genericMinimalParabolic`. The factor condition
  `f₀ ∘ i₀ = a ∘ l ∘ p` holds because the Levi maps of `d₀` and `d` both compose to the
  centralizer inclusion (`levi_comp`).
- `parabolicDataOnTorus d₀ d ν₀ J h`: the presentation `d` with the same parabolic, Levi and
  radical maps and this new root presentation.
- `presentationForm d`: the Weyl-induced form of a presentation, as used by the threshold
  regions. `presentationForm_parabolicDataOnTorus`: the re-presented `d` has the form of `d₀`.
  The two forms are built from the same torus and factor; the two `Fintype` instances on the
  relative Weyl group agree by `Subsingleton.elim`, and then the equality is `rfl`.

### A common point of the four regions (section `Regions`)

Fix presentations `dθ`, `dp`, `dm` of `s·P`, `P_s`, `P̃_s` on one split component `a`.

- `sign_relation_reverse`: a relative root `α` with `⟨α, dp⟩ > 0` and `⟨α, dθ⟩ < 0` has
  `⟨α, dm⟩ < 0`; here `⟨α, d⟩` is the pairing with the split-component cocharacter of `d`.
  Proof: `−α` is a relative root (`parabolic_neg_mem_relativeRoots`). It is positive for `dθ` and
  negative for `dp`, so it is positive for `dm` by `sign_relation` (module
  `RationalWeakExpansionJointDomainProof`).
- `exists_chain_region_point`: assume `presentationForm dp = presentationForm dθ`. Then for any
  thresholds `R₁, …, R₄` there is an unramified parameter `w` of `Z_G(θ_s)` such that
  - `w` is in the strict region of threshold `R₁` for (`dθ`, `dp`), and
  - `w⁻¹` is in the strict regions of thresholds `R₂`, `R₃`, `R₄` for (`dθ`, `dm`), (`dp`, `dθ`)
    and (`dp`, `dm`).

  The direction is the split-component cocharacter of `dm`.
  `rootThresholdRegion_nonempty_of_positivePairing`, for the nondegenerate form of `dθ`
  (`weylInducedCharacterForm_nondegenerate`), gives a real point `x` whose pairing with every
  `β` with `⟨β, dm⟩ > 0` exceeds `max (max R₁ R₂) (max R₃ R₄)`. Hence the pairing of `−x` with
  every `α` with `⟨α, dm⟩ < 0` exceeds the same bound.
  `exists_positiveImageCharacter_extension_of_injective` realizes `x` as the normalized real part
  of an unramified character `w`. Then `w⁻¹` has real part `−x`
  (`SplitTorus.normalizedRealPart_inv`). The four memberships are read through
  `mem_parabolicUnramifiedIntertwiningRegion`; for regions 3 and 4 the form of `dp` is first
  replaced by that of `dθ`. A root `α` tested by a region satisfies:
  1. `⟨α, dθ⟩ > 0` and `⟨α, dp⟩ < 0`, so `⟨α, dm⟩ > 0` by `sign_relation`, and `x` passes;
  2. `⟨α, dm⟩ < 0` directly, and `−x` passes;
  3. `⟨α, dp⟩ > 0` and `⟨α, dθ⟩ < 0`, so `⟨α, dm⟩ < 0` by `sign_relation_reverse`, and `−x`
     passes;
  4. `⟨α, dm⟩ < 0` directly, and `−x` passes.

### Assembly (section `Final`)

- `chainDomain_interior_nonempty_of_data`: assume presentations `dθ`, `dp`, `dm` and opposite data
  on one split component with `presentationForm dp = presentationForm dθ`, together with the
  hypotheses of the statement. Then the interior of `chainDomain … A A'` is nonempty.
  `exists_threshold_mem_pairFullDomainRegion_of_data` gives one threshold per integral, for the
  pairs (`dθ`, `dp`) on `A` with `G(F) = (s·P)(F) K`, (`dθ`, `dm`) on `A'` with the same
  decomposition, and (`dp`, `dθ`), (`dp`, `dm`) on `A'` with `G(F) = P_s(F) K`.
  `exists_chain_region_point` gives a common point `w₀`. Consider the set of `w` in the first
  region with `w⁻¹` in the other three. It is open (`isOpen_parabolicUnramifiedIntertwiningRegion`
  and continuity of inversion), contains `w₀`, and lies in `chainDomain`.
- `chainDomainInteriorNonempty`: a split component `a` of `Z_G(θ_s)` comes from
  `splitComponentStatement`, and presentations `dθ`, `dp₀`, `dm` from
  `DynamicCommonLeviPresentations.parabolicData`. `exists_splitComponent_cocharacter` lifts
  `θ_s` and `ζ'` to cocharacters `θ_T`, `ζ'_T` of `T_s` (as in `sign_relation`), and
  `groupHom_auxiliary_comp` shows that `N₊ζ'_T + θ_T` lifts `ψ₊`, with
  `N₊ = auxiliaryMultiplicity i ζ' (conjugatedCocharacter i ζ n)`. Its image
  `ξ = (N₊ζ'_T + θ_T) ≫ dθ.r.data.f` satisfies `ξ ∘ i_θ = ψ₊` by the factor condition of `dθ`.
  `exists_isCompatible_on_torus` and `parabolicDataOnTorus` give a presentation `dp` of `P_s` on the
  torus of `dθ`, and `presentationForm_parabolicDataOnTorus` gives the equality of forms. The
  relative Weyl groups are finite (`finite_relativeWeylGroup`), the opposite data come from
  `DynamicCommonLeviPresentations.oppositeData`, and `chainDomain_interior_nonempty_of_data`
  applies.

## Relation to the source

Source: J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333, registered as
`waldspurger-2003-plancherel` (SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`); PDF page = printed
page − 234.

- Théorème IV.1.1 (printed p. 278) gives convergence of `J_{P'|P}(π ⊗ χ)` when
  `⟨Re χ, α⟩ > R` for all `α ∈ Σ(P) ∩ Σ(P̄')`. The thresholds used here have this shape. They
  come from the bounded-coefficient version in `ActualCommonLeviUnitaryThreshold`, not from
  IV.1.1 itself.
- V.1 and the proof of Proposition V.1.1 (printed pp. 288–292) use the four operators of the
  chain through their rational continuations.

Simultaneous convergence of the four integrals is a **derived** statement; the source does not
state it. The Markdown of `RationalWeakExpansionChainDomain` gives the plan: a real part far out
in the direction `−ζ'_T`. The proof follows it with one change. The direction is the
split-component cocharacter of the presentation of `P̃_s`, which gives the sign conditions through
`sign_relation` and `sign_relation_reverse` without computing with `ζ'_T`.

## Imports

`RationalWeakExpansionChainDomain` (the statement; through it `RationalWeakExpansionJointDomainProof`
with `sign_relation`, `exists_splitComponent_cocharacter`, `groupHom_auxiliary_comp`, and
`ActualCommonLeviUnitaryThreshold`), `ParabolicRootPresentationExistenceReduction`
(`exists_generic_standardFace_realizing`), `RelativeRootNegationProof` (`relativeRootNegation`)
and `GenericMinimalParabolicProof` (`genericMinimalParabolic`). No new axioms, no `sorry`.
