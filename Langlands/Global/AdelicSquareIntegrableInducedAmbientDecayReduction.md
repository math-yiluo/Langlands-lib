# Siegel-set decay of `A^2_P` on the Levi from decay on the ambient chamber

Module `Langlands.Global.AdelicSquareIntegrableInducedAmbientDecayReduction`, namespace
`Langlands.Global`.

The module states one proposition, `SquareIntegrableInducedFormAmbientDecayStatement`, and proves

```
theorem squareIntegrableInducedFormSiegelDecay_of_ambientDecay
    (hC : SiegelSetupConjugacyStatement)
    (hA : SquareIntegrableInducedFormAmbientDecayStatement) :
    SquareIntegrableInducedFormSiegelDecayStatement
```

with two auxiliary theorems in the namespace `StandardParabolicFamily`. Neither
`SquareIntegrableInducedFormAmbientDecayStatement` nor `SiegelSetupConjugacyStatement`
(module `Langlands.Global.AdelicSiegelSetupConjugacyStatement`) is proved in this file, so the
main theorem is a reduction: it does not prove `SquareIntegrableInducedFormSiegelDecayStatement`
(module `Langlands.Global.AdelicSquareIntegrableInducedSiegelDecayReduction`) unconditionally.
The main theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

- P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107, registered
  as `delorme-2023-spectral-theorem-langlands`: §2, pp. 7–8, Siegel domains (2.3), the height
  `σ` with (2.7)–(2.8) and Lemma 2.1; §3.4, p. 15, the inclusion `𝒜^2(G) ⊂ 𝒞(G)`, which is
  said there to follow from Lemmas I.4.1 and I.4.11 of Mœglin–Waldspurger. The proposition
  below is the corresponding estimate for inducing forms, near the Levi `M` of `P`.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series* (1995),
  registered as `moeglin-waldspurger-1995-spectral-decomposition`, chapter file
  `05.4_pp_49_77_Upper_bounds_as_functions_of_the_constant_term.pdf`: I.4.1, p. 49, and
  I.4.11, pp. 74–77.
  - *I.4.1.* An automorphic form `φ` on `G(k) \ G` is bounded on a Siegel set by a constant
    times the sum of the terms
    `m_{P₀}(g)^{Re π + μ^{M′} + ρ_{P′}} (1 + ‖log_{M′} m_{P′}(g)‖)^{deg Q}` over the standard
    parabolics `P′ = M′U′` and the cuspidal data `(Q, π, ψ)` of `φ` along `P′`. Here `μ` is
    an arbitrary auxiliary parameter in `Re X_{M₀}` and `μ^{M′}` is its projection onto
    `Re X_{M₀}^{M′}`. The first form of the lemma is the case `μ = 0`.
  - *I.4.11, statement.* An automorphic form `φ` with unitary central character is square
    integrable exactly when, for every standard parabolic `P′ = M′U′` and every `π` in the
    cuspidal support `Π₀(M′, φ)` of `φ` along `P′`, `Re π` is a combination of the roots in
    `Δ_{M′}` with strictly negative coefficients. By Remark (b), p. 75, this says
    `⟨ϖ_α̌, Re π⟩ < 0` for all `α ∈ Δ_{M′}`, where the `ϖ_α̌` form the basis dual to `Δ_{M′}`.
  - *I.4.11, sufficiency (p. 75).* By I.4.1 it suffices to find `μ` making each term of the
    bound square integrable on `A_G \ S`. For this it suffices that
    `⟨ϖ_α̌, Re π + μ^{M′} + ρ_{P′} - ρ₀⟩ < 0` for all `α ∈ Δ₀`, with the `ϖ_α̌` now dual to
    `Δ₀`. This is the inequality (1) of the proof. For the simple roots `α` of `M′` it holds
    for a suitable `μ`, and for the other `α` it is the hypothesis on `Re π`.
  - *I.4.11, necessity (pp. 75–77).* Let `P′` be the maximal proper parabolic attached to a
    simple root `α₀`, and let `S(α₀)` be the part of the Siegel set `S` where the coordinate
    of `α₀` is strictly larger than those of the other simple roots. Lemmas I.2.7 and I.2.10
    give the square integrability of the remainder `φ - φ_{P′}` on `A_G \ S(α₀)` (p. 76).
    Since `φ` is square integrable, so is the constant term `φ_{P′}` there. By Fubini, for
    `g ∈ S` outside a set of measure zero, the function `a ↦ a^{-ρ_{P′}} φ_{P′}(a g)` is square
    integrable on a part `a^α > c_g` of `A_G \ A_{M′}`. An integration over `A_G \ A_{M′}` then
    gives `⟨ϖ_α̌, Re λ⟩ < 0` for the exponents `λ` of that function (p. 77).

  Lemma I.2.10 is in the chapter file
  `05.2_pp_18_40_Automorphic_forms_growth_constant_terms.pdf`, pp. 30–33.

## `SquareIntegrableInducedFormAmbientDecayStatement`

Hypotheses: those of `SquareIntegrableInducedFormSiegelDecayStatement` before its quantifier on
the Siegel setup of the Levi, together with `0 < N`. These are a number field `F`, a connected
reductive `G`, a subgroup `K` with `IsMaximalCompactSubgroup F G K`, a closed matrix embedding
`rho : MatrixRepresentation G (Fin N)` with `0 < N`, `hsmooth` and `hcalc`, a compatible family
`𝓕` of standard parabolics with `hK : IsIwasawaCompact (𝓕.p 𝓕.bot) K`, a standard index `J`,
and `φ : G(𝔸) → ℂ` with
`IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (𝓕.p J) (𝓕.iU J) (𝓕.l J) φ`.

Conclusion: for every algebraic Siegel setup `(𝓕.T, 𝓕.i, 𝓕.ν, T₀, j)` of `G` on the maximal
split torus of the family (`IsSiegelAlgebraicSetup F G 𝓕.T 𝓕.i 𝓕.ν T₀ j`),

`𝓕.HasSiegelLogDecayAlongLevi j rho J φ`.

By the definition in `Langlands.Global.AdelicLeviSiegelDecay`, this says: for every threshold
`t`, compact `Ω ⊆ G(𝔸)`, real `B ≥ 0` and `p : ℕ` there is `C ≥ 0` such that

`‖φ(a(y) x)‖ · σ(y)^p ≤ C · δ₀(y)^{1/2}`

for every `y` in the weak simple-root chamber of threshold `t` of the positive torus of the
setup (`weakSimpleRootChamber`) whose logarithms `log |β(y)|` at the simple roots `β ∉ J` are
at most `B`, and every `x ∈ Ω`. Here `a(y)` is the image of `y` in `G(𝔸)` (`positiveMap`),
`σ(y) = 1 + log ‖a(y)‖` is its logarithmic height for `rho`, and `δ₀ = siegelModulus` is the
modulus of the minimal parabolic of the setup.

*Provenance (derived; the argument of the proof of Mœglin–Waldspurger I.4.11, carried out
relative to `P = P_J` on `G`).* Write `M = M_J`, and `H = H_J + H^J` for the logarithm of `y`,
with `H_J` in the Lie algebra of the split centre `A_M` and `H^J` in its complement `𝔞₀^M`.

The chamber conditions give `α(H^J) = α(H) ≥ log t` for `α ∈ J`, because the roots of `M`
vanish on `H_J`, and `log t ≤ β(H) ≤ B` for `β ∉ J`. On this part of the chamber the height
`σ(y)` is comparable with `1 + ‖H^J‖`:

- *`σ(y) ≪ 1 + ‖H^J‖`.* Since `H^J` lies in a translate of the positive chamber of `M` and
  `⟨β, α^∨⟩ ≤ 0` for `α ∈ J` and `β ∉ J`, `β(H^J)` is bounded above and
  `|β(H^J)| ≪ 1 + ‖H^J‖`. Hence `β(H_J) = β(H) - β(H^J)` is bounded below and
  `≪ 1 + ‖H^J‖`. The setup torus lies in the derived group, so `H_J` has no component in the centre
  of `G` and the `β ∉ J` are coordinates for it. Therefore `‖H_J‖ ≪ 1 + ‖H^J‖`, and
  `σ(y) ≪ 1 + ‖H‖ ≪ 1 + ‖H^J‖` by Delorme's (2.7)–(2.8).
- *`1 + ‖H^J‖ ≪ σ(y)`.* The absolute logarithm of every rational character of the torus is at
  most a constant times the logarithmic height of a closed embedding. For the simple roots this
  is `|α(H)| ≪ σ(y)`. The simple roots `α ∈ J` of `M` are coordinates on `𝔞₀^M`, and
  `α(H^J) = α(H)` for them, so `‖H^J‖ ≪ max_{α ∈ J} |α(H)| ≪ σ(y)`. The proof of
  `StandardParabolicFamily.exists_leviChamberLogDecay` uses this estimate to pass from `σ` to
  the root logarithms of the Levi.

The split-component equivariance of `φ` (`IsSplitComponentEquivariant`) gives
`φ(a(y) x) = δ_P(e^{H_J})^{1/2} φ(e^{H^J} x)`. Also `δ₀(y) = δ_P(e^{H_J}) · δ_{P₀^M}(e^{H^J})`,
because `δ_P` is a rational character of `M`. Cancelling the positive factor
`δ_P(e^{H_J})^{1/2}`, the estimate of the statement becomes

`‖φ(e^{H^J} x)‖ · σ(y)^p ≤ C · δ_{P₀^M}(e^{H^J})^{1/2}`.

By the second comparison this gives, for every `p`, a bound
`‖φ(e^{H^J} x)‖ · (1 + ‖H^J‖)^p ≪ δ_{P₀^M}(e^{H^J})^{1/2}`: near the Levi, `φ` decays faster
than every power of `1 + ‖H^J‖`, relative to `δ_{P₀^M}^{1/2}`. By the first comparison nothing
is lost, since such bounds for all `p` give back the estimate of the statement.

This decay is derived from square integrability without passing to the slices of `φ` on `M`, and
so without central characters on `M` or a choice of `K` in good position. It works with `φ` on
`G`, uniformly for right factors `x` in compact sets. For `α ∈ J`, put `Q = J ∖ α`, and let
`C_Q` be the constant term along `P_Q`.

1. *Tempered growth.* Every right derivative `Dφ` satisfies `|Dφ(a(y) x)| ≪ δ₀(y)^{1/2}` on the
   whole weak chamber of `G`, uniformly for `x` in a compact set.
   - A smooth function that is finite under `K ∩ G(𝔸_∞)` and under the centre of the enveloping
     algebra satisfies the local `L²` bound `|Dφ(g)|² ≪ ∫_S |φ(g s)|² ds` for a fixed compact `S`,
     by elliptic regularity on `G(𝔸_∞)`.
   - At `g = ι(m) x` with `m ∈ M(𝔸)¹`, the Iwasawa integration formula for `G(𝔸) = P(𝔸) K` and the
     left `U(𝔸)`-invariance of `φ` bound the right side by the mass of `|φ(ι(m n) k)|²` over `n`
     in a compact subset of `M(𝔸)¹` and `k ∈ K`. The split-component equivariance removes the
     `A_M`-direction.
   - Folding onto `M(F) \ M(𝔸)¹` costs at most the number of rational points of `M` in `m E m⁻¹`,
     which is `≪ δ_{P₀^M}` at the Siegel points `m` of `M`.
   - The resulting integral over `K × M(F) \ M(𝔸)¹` is finite by the square-integrability
     condition defining `A^2_P`.
   - The decomposition `H = H_J + H^J` transfers the bound from the chambers of `M` to the
     chambers of `G`.
2. *Exponents (the necessity part of I.4.11).* The constant term `C_Q φ` is a finite sum of
   generalized eigenfunctions of the split component of `P_Q`, indexed by exponents
   (Mœglin–Waldspurger I.3.1–I.3.2; Delorme 2023, (3.2)). By the equivariance, these exponents
   are unitary along `A_M`. Square integrability excludes the exponents that are also unitary
   along the fundamental ray of `α` in the split component of `P_Q`. That is, the weak constant
   term of `φ` along `P_Q` vanishes.
3. *Decay (derived).* Two bounds relative to the half modulus `δ₀^{1/2}` are added.
   - *Constant term.* With the growth of step 1 and step 2, the exponents of `C_Q φ` along that
     ray, normalized by the half modulus, are strictly subunitary. So there is `ε > 0` such
     that, on the part of the chamber where `log|α(y)| ≥ 0`, the normalized constant term
     `C_Q φ(a(y) x) / δ₀(y)^{1/2}` is at most a constant times a power of `σ(y)` times
     `e^{-ε log|α(y)|}`. The constant term `C_Q φ` itself need not decay. This is the
     exponential damping of the sufficiency part of the proof of I.4.11, p. 75, where the
     exponents of the bound of I.4.1 are strictly negative after subtracting `ρ₀`. There it
     yields square integrability; here it yields a pointwise bound.
   - *Remainder.* The remainder `φ - C_Q φ` has zero constant term along the maximal parabolic
     `P_{Δ ∖ α}`. Together with the growth of its first derivatives, this gives the gain
     `|α|^{-1/[F:ℚ]}`, relative to `δ₀^{1/2}` and up to a power of `σ`. This bound is not
     obtained from the constant term. It is an estimate of the kind of Lemma I.2.10, which the
     necessity part of the proof of I.4.11 uses for the maximal remainder at p. 76.
   - *Combination.* The sum of the two bounds is a one-root exponential gain for `φ`, relative
     to `δ₀^{1/2}` and up to a power of `σ`, where `log|α(y)| ≥ 0`. Apply it to the root
     `α ∈ J` with the largest logarithm. When the logarithms of the simple roots outside `J`
     are bounded, exponential decay in that largest logarithm absorbs every power of `σ`. When
     no logarithm `log|α(y)|`, `α ∈ J`, is positive, `σ(y)` is bounded and step 1 suffices.

Steps 1–3 use only the hypotheses of the statement. These are `IsSquareIntegrableInducedForm`
for a maximal compact `K` with `P₀(𝔸) K = G(𝔸)`, and a closed matrix embedding of positive size.

The statement is the input `hDecay` of `StandardParabolicFamily.exists_leviChamberLogDecay`
(module `Langlands.Global.AdelicLeviSiegelDecay`), which restricts such ambient decay to the
positive chamber of the Levi.

## The auxiliary theorems

`StandardParabolicFamily.splitComponentRepresentation_eq_of_isSplitComponentEquivariant`: a
function `φ` with `IsSplitComponentEquivariant (𝓕.p J) (𝓕.l J) φ` satisfies
`𝓕.splitComponentRepresentation J b φ = parameterPower F (𝓕.P J) (0 + halfModulusParameter F (𝓕.P J)) b • φ`
for every point `b` of the positive split component. *Proof.* `b` is the image of a point `b'`
of the split component `A_M`, which lies in the canonical split-centre subgroup of `M(𝔸)`
(`RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup`). The left translation by `b` is
then the equivariance identity `φ(b g) = δ_P(b)^{1/2} φ(g)`.

`StandardParabolicFamily.exists_leviSiegelDecay_of_ambientDecay`: let `(T₀, j)` be a Siegel setup
of `G` and `(T₁, k)` a Siegel setup of `M` on `𝓕.T` with the Levi torus `𝓕.torus J`, let
`0 < N`, let `rho` be closed, and let `φ` be split-component equivariant with
`𝓕.HasSiegelLogDecayAlongLevi j rho J φ`. Then for all compact factors `C` of the minimal
parabolic of `M`, every threshold `t`, compact `Ω ⊆ M(𝔸)`, compact `Ω' ⊆ G(𝔸)` and `n : ℕ` there
is `B` with

`‖φ(ι(x) w)‖ · σ_M(x)^n ≤ B · siegelModulus_M(a)^{1/2}`

for every `a`, every `x ∈ M(𝔸)^1` with `IsSiegelPoint F M 𝓕.T (𝓕.torus J) 𝓕.ν T₁ k C t Ω a x`
and every `w ∈ Ω'`. Here `ι = map F M G (𝓕.l J ≫ 𝓕.p J)` and `σ_M` is the logarithmic height
for `rho` restricted to `M`. *Proof.* `exists_isCompact_siegelPoint_eq_mul` gives a compact
`Y ⊆ M(𝔸)` such that each such `x` is `b(a) y` with `y ∈ Y`, `b(a)` the image of `a` in `M(𝔸)`.
`ConeShiftDecay.exists_adelicLogHeight_le` gives `c ≥ 0` with
`σ_M(b(a) y) ≤ c · σ_r(a)` for `y ∈ Y`, where `σ_r(a) = 1 + ∑_α |log |α(a)||` is the root size
`siegelRootLogSize` (each single term is at most the sum, `single_le_finsum`). The previous
theorem makes `φ` an eigenvector of the positive split component with the unitary parameter `0`,
so `exists_leviChamberLogDecay`, applied to the compact set `ι(Y) Ω'`, gives
`‖φ(ι(b(a)) ι(y) w)‖ σ_r(a)^n ≤ C₀ · siegelModulus_M(a)^{1/2}` for `a` in the chamber of
threshold `t`, which contains the coordinates of Siegel points. Then `B = c^n C₀`.

## The main theorem

*Proof of `squareIntegrableInducedFormSiegelDecay_of_ambientDecay`.* Fix the data of
`SquareIntegrableInducedFormSiegelDecayStatement`, a Siegel setup `(T, i, ν, T₀, j)` of `M`,
compact factors `C`, a threshold `t`, a compact `Ω ⊆ M(𝔸)` and `n`.

- If `N = 0`, the closed embedding `rho` makes `G(𝔸)` trivial, so `M(𝔸)` and the adelic points of
  `T` are trivial too, and `siegelModulus(a) = 1` for all `a`. The constant
  `B = ‖φ(1)‖ · σ_M(1)^n` works.
- If `0 < N`, choose a Siegel setup `(T₀G, jG)` of `G` on the family torus
  (`exists_isSiegelAlgebraicSetup`) and a Siegel setup `(T₁, k)` of `M` on it with the Levi
  torus (`StandardParabolicFamily.exists_leviSiegelAlgebraicSetup`). The hypothesis `hA` gives
  `HasSiegelLogDecayAlongLevi` for `φ` and `(T₀G, jG)`. The hypothesis `hC`, applied to `M`,
  gives `q ∈ M(F)` and Siegel data `C'`, `t'`, `Ω₁` of `(T₁, k)` such that for every Siegel point
  `x` with coordinate `a` of the given setup, `q x` is a Siegel point of `(T₁, k)` with a
  coordinate `a'` of the same modulus. The previous theorem with `Ω' = K` bounds
  `‖φ(ι(q x) w)‖ σ_M(q x)^n` by `B · siegelModulus(a)^{1/2}` for `x ∈ M(𝔸)^1` (then
  `q x ∈ M(𝔸)^1` as well) and `w ∈ K`. Left invariance of `φ` under `ι(M(F))`, a part of
  `IsSquareIntegrableInducedForm`, gives `φ(ι(q x) w) = φ(ι(x) w)`, and
  `exists_adelicLogHeight_mul_left_le` gives `L ≥ 1` with `σ_M(x) ≤ L σ_M(q x)`. Hence
  `‖φ(ι(x) w)‖ ≤ L^n B · siegelModulus(a)^{1/2} / σ_M(x)^n`.
