# Transport and twisting of local character values

Module `Langlands.Representation.Character.CharacterValueTransport`, namespace
`Langlands.JacquetLanglands`.

The module proves two elementary properties of the Library's local character values
`HasCharacterValue ρ hρ g c` (`Langlands.JacquetLanglands.HasCharacterValue`: for the Borel
σ-algebra and every Haar measure `μ` on `G`, the distribution character
`Character.distribution μ ρ hρ` agrees with `c · μ` on the test functions supported in some open
neighbourhood of `g`). Throughout, `G` and `H` are Hausdorff topological groups that are locally
compact and totally disconnected, and `V` is a complex vector space. The module states no
`Prop`-valued statement of its own.

## Results

### Transport along topological group isomorphisms

Let `e : H ≃ₜ* G` be an isomorphism of topological groups, `ρ` an admissible representation of
`G` on `V` and `ρ.comp e.toMonoidHom` its pullback to `H`, also assumed admissible (the Library
theorem `isAdmissible_comp_continuousMulEquiv_iff` shows the two admissibility conditions are
equivalent).

- `distribution_comp_continuousMulEquiv`: for Borel σ-algebras, left-invariant measures `μ` on
  `G` and `ν` on `H` that are finite on compact sets, with `e` measure preserving from `ν` to
  `μ`, and a test function `f` on `H`,
  `distribution ν (ρ ∘ e) f = distribution μ ρ (f ∘ e⁻¹)`
  (the test function `f ∘ e⁻¹` is `Hecke.TestFunction.pullback e.symm.toHomeomorph f`).
- `hasLocalValue_comp_continuousMulEquiv_iff`: under the same hypotheses, the distribution
  character of `ρ ∘ e` has the local value `c` at `h` relative to `ν` if and only if that of `ρ`
  has the local value `c` at `e h` relative to `μ`.
- `hasCharacterValue_comp_continuousMulEquiv_iff`: `ρ ∘ e` has the character value `c` at `h`
  if and only if `ρ` has the character value `c` at `e h`.

### Twisting by a character

- `HasCharacterValue.twist`: let `χ : G →* ℂˣ` be a character whose kernel is open, `ρ` an
  admissible representation of `G` whose twist `twist χ ρ` (the action `g ↦ χ(g) ρ(g)` on the
  same space) is admissible, and suppose `ρ` has the character value `c` at `g`. Then
  `twist χ ρ` has the character value `χ(g) c` at `g`.

## Proof

For `distribution_comp_continuousMulEquiv`, both sides are traces of integrated actions on
`V`; the integrands agree after the change of variables `x ↦ e x`
(`AlgebraicIntegral.integral_comp_measurePreserving`), because
`f(e⁻¹(e x)) ρ(e x) v = f(x) ρ(e x) v`.

For `hasLocalValue_comp_continuousMulEquiv_iff`, open neighbourhoods `U` of `e h` and `e⁻¹(U)`
of `h` correspond, and so do test functions supported in them (pullback along `e` or `e⁻¹`).
The integrals `∫ f ∘ e ∂ν` and `∫ f ∂μ` agree by `MeasurePreserving.integral_comp`.

For `hasCharacterValue_comp_continuousMulEquiv_iff`, equip both groups with their Borel
σ-algebras. A Haar measure `μ` on `G` gives the Haar measure `ν = e⁻¹_* μ` on `H`
(`ContinuousMulEquiv.isHaarMeasure_map`), for which `e` is measure preserving, and a Haar measure
`ν` on `H` gives `μ = e_* ν`; in both directions the previous result applies.

For `HasCharacterValue.twist`, the function `x ↦ χ(x)` is locally constant because its kernel
is open. Given a neighbourhood `U` of `g` on which the character of `ρ` is `c · μ`, intersect it
with the coset `g · ker χ`. For `f` supported there, `χ · f = χ(g) f`, and the Library theorem
`Character.distribution_twist_weightedTest` gives
`distribution μ (twist χ ρ) f = distribution μ ρ (χ · f) = χ(g) · c · ∫ f ∂μ`.

## Source

Both facts are standard and are used without comment in the literature; for instance,
L. Clozel, *The Schwartz space of a reductive p-adic group*, in *Harmonic Analysis on Reductive
Groups* (W. Barker and P. Sally, eds.), Progress in Mathematics 101, Birkhäuser, 1991, §3,
proof of Proposition 4 (printed p. 107), passes between the character of the unnormalized
Jacquet module `π_N` and that of the normalized Jacquet module `π̃_N = δ_P^{-1/2} π_N`, an
instance of the twisting formula. The Lean results are formulated for the Library's local
character values `HasCharacterValue`.
