# Regular parameters in the relative parameter space

Module `Langlands.Global.AdelicRelativeRegularParameters` shows that the
regularity condition on Eisenstein parameters can be met inside the relative
parameter space `(𝔞_M^G)^*`, for every threshold.

## Setting

`G` is an affine group scheme of locally finite type over a number field
`F`, and
`r : ParabolicRootPresentation p l a` presents a parabolic `p : P → G` with
rational Levi `l : M → P` and split component `a : A → M`. `A` and the
presentation's maximal split torus `T` are split tori (`hA`, `hT`). The
torus inclusion of `T` and the factorization `f : A → T` are
monomorphisms, and the relative Weyl group of `T` is finite. For the theorem,
`P` is affine and `p` is a closed immersion.

## Main declarations

- `relativeRegularParameters r hA hT R` is the set of real parameters
  `x ∈ X^*(P) ⊗ ℝ` with
  - `x ∈ relativeParameterSpace p`, so `x` pairs to zero with the height of
    every point of `P(𝔸)` whose image lies in the split component `A_G` of
    `G(𝔸)` (module `Langlands.Global.AdelicParabolicSpectrum`);
  - `r.IsRegularParameter hA hT R (realToComplexParameter P x)`, so
    `R < B(x|_A, α)` for every root `α` of `A` in the unipotent radical.
    `B` is the Weyl-induced positive definite form
    `weylInducedCharacterForm` on `X^*(A) ⊗ ℝ`. The predicate is the one in
    `Langlands.Global.AdelicEisensteinConvergenceStatement`, applied to the
    complex parameter of `x`. The real part of that parameter is `x` itself.
- `relativeRegularParameters_nonempty r hA hT R`: this set is nonempty for
  every real `R`.

## Proof

The Library theorem `ParabolicRootPresentation.exists_regularParameter`
(module `Langlands.Global.AdelicEisensteinRegularRegion`) gives regular
parameters with no relative condition. The proof here follows it, but on a
subspace.

1. *The split component of `G` factors through `A`.* Write `i₀ : T₀ → G`
   for the canonical split component of `G` (`canonicalComponent`). Apply
   `ParabolicRootPresentation.intermediateSplitComponentFactor` (module
   `Langlands.GroupScheme.Rational.NestedSplitComponentFactorization`) to the
   identity of `G` and to `l ≫ p`. This gives `t : T₀ → A` with
   `t ≫ a ≫ l ≫ p = i₀`. Since `p` is a monomorphism,
   `splitCentreParabolicLift r = t ≫ a ≫ l`.
2. *Roots vanish on `T₀`.* The composite `t ≫ f ≫ i` is `i₀`, which is
   central. `root_restrict_eq_zero_of_isCentral` (module
   `Langlands.GroupScheme.Rational.CentralRootRestriction`) therefore gives
   `t^*(f^*β) = 0` for every relative root `β` of `T`. So every unipotent
   root `α = f^*β` lies in the subspace
   `W = ker(t^* : X^*(A) ⊗ ℝ → X^*(T₀) ⊗ ℝ)`.
3. *Choice on `W`.* The restriction of `B` to `W` is positive definite,
   hence nondegenerate. Put `s = max R 0 + 1`. Let `w ∈ W` represent the
   functional `y ↦ s · ⟨y, ν_A⟩` on `W`, where `ν_A` is the split
   component's defining cocharacter (`splitComponentEvaluation`). Then
   `B(w, y) = s · ⟨y, ν_A⟩` for `y ∈ W`. Every unipotent root `α` has
   integral pairing `⟨α, ν_A⟩ ≥ 1` (`restrict_positive_eq_zero_or_mem`), so
   `B(w, α) ≥ s > R`.
4. *Lift.* Real restriction from `X^*(P) ⊗ ℝ` to `X^*(A) ⊗ ℝ` along `a ≫ l`
   is surjective. The module has a private copy of the Library's private
   lemma `realParameterRestriction_surjective`, which also appears in
   `Langlands.Global.AdelicEisensteinRegularRegion`. Choose `u` restricting
   to `w`. By `relativeParameterSpace_eq_ker_centralRestriction` (module
   `Langlands.Global.AdelicRelativeAmbientParameterProduct`), `u` is
   relative because its pullback along `splitCentreParabolicLift r` is
   `t^*w = 0`. The real part of `realToComplexParameter P u` is `u`, so the
   regularity bound of step 3 is the bound the predicate asks for.

## Role and sources

Mœglin and Waldspurger set up the scalar product of pseudo-Eisenstein
series at the end of §II.1 (C. Mœglin and J.-L. Waldspurger, *Le spectre
résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), printed pp. 644–645). For a
Levi with blocks of sizes `N₁, …, N_m`, printed p. 644 defines `X(M)` as
the complex hyperplane `{s ∈ ℂ^m | ∑ᵢ Nᵢ sᵢ = 0}`. On printed p. 645 they
fix a "very dominant" `λ ∈ X(M) ∩ ℝ^m`, that is, one for which every
adjacent difference `λᵢ − λᵢ₊₁` is sufficiently large, and integrate over
the contour `{s ∈ X(M) | Re s = λ}`. The theorem here gives such a contour
point in the Library's setting: a relative parameter beyond any regularity
threshold. In the contour identity for
compact height wave packets
(`exists_integral_compactHeightWavePacketGram_coordinates`, module
`Langlands.Global.AdelicCompactHeightWavePacketGramCoordinates`), the
contour points are real parameters `eJ σJ` in the relative parameter space
that are `RJ`-regular, for a threshold `RJ` that the theorem produces. This
module does not import that one. The proof is the Library's own linear algebra and
follows no printed argument.
