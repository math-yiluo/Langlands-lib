import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagram
import Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentImage

/-!
# Archimedean inputs of MW §I.11: Lemma I.8 for discrete series, Proposition I.9 and segment quotients

Mœglin–Waldspurger (1989), for `F = ℝ` and `F = ℂ`: §I.8, Lemma (ii), p. 634, in the form
used in §I.10 and §I.11, pp. 639–643, for discrete series blocks; §I.9, Proposition, p. 638,
in the special case used in §I.11, p. 642; and the existence of blocks realizing MW's
`J(δ, a, a + k)` (§I.5, p. 612) for discrete series `δ`.

* `DiscreteSeriesSegmentDiagramFor` is the diagram of `SegmentDiagramFor` for irreducible
  admissible discrete series blocks `π_i`, with `ε = 1`, where `J_i` is any block realizing
  `J(π_i, x_i, x_i + k_i)` at an arbitrary real position `x_i`.
* `SegmentHeadProductIrreducibleFor` is the irreducibility of
  `J(δ_1, v_1 + a, v_1 + b) × ⋯ × J(δ_q, v_q + a, v_q + b)` for discrete series `δ_l` and
  `|v_l| < 1/2`.
* `SegmentQuotientExistenceFor` gives, for a discrete series `δ`, a block realizing
  `J(δ, a, a + k)`.

See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- MW §I.8, Lemma (ii), with hypothesis (P) obtained from (a) and (c) as in §I.10, p. 639,
for the archimedean data `S` of `F` and the additive character `ψ_c` (`c ∈ Fˣ`), for discrete
series and segments at arbitrary real positions. Let `π_i` (`i < m`) be irreducible admissible
discrete series blocks of `GL_{n_i + 1}(F)` (MW §I.3), `x_i ∈ ℝ`, and `J_i` a block realizing
`J(π_i, x_i, x_i + k_i)` (`IsSegmentQuotient`): an irreducible quotient of
`π_i[x_i + k_i] × ⋯ × π_i[x_i]`. With `b_i = k_i / 2` and `μ(t)_i = t_i + x_i + b_i`, the
segment `i` of `λ(t)` is `(b_i + μ(t)_i, …, -b_i + μ(t)_i)`, so that `λ(0)` lists the
exponents of `J_i`, and `I(J, t)` is the induction of `J_1[t_1] ⊗ ⋯ ⊗ J_m[t_m]`; in MW's
centred notation `J_i` is `J(π_i, -b_i, b_i)[x_i + b_i]` and MW's parameter is `μ(t)`. Let
`σ, w' ∈ S_r`, `s ∈ ℂ^m`, `π' = w'⁻¹ π` and `λ'(t) = w'⁻¹ λ(t)`. The operators are
`A₁ = N(w', π', λ'(t))`, `A₂ = N(w, w'π', w'λ'(t))`, `A₃ = N(ww', π', λ'(t))`,
`A₄ = N(σw, w'π', w'λ'(t))`, `A₅ = N(σww', π', λ'(t))` and `N(σ, ww'π', ww'λ'(t))`, as
families in `t ∈ ℂ^m`. Assume (a) `Re(λ'(s)_i - λ'(s)_j) > -1` for `i < j`, (b) `σ`
increasing on each segment and (c) `Re(μ(s)_i - μ(s)_j) > -1` for `i < j`. Then the
conclusions of `SegmentDiagramFor` hold: there are injective maps of `(𝔤, K)`-modules
`E(t) : I(J, t) → I(ww'π', ww'λ'(t))`, given by one map on the compact charts, whose image is
the image of `A₂` wherever `A₂` has a value, such that the family
`N_σ(t) = N(σ, ww'π', ww'λ'(t)) ∘ E(t)`, presented by the presentations `Q` with
`den₆ • Q.num = Q.den • (num₆ ∘ E)` for a presentation `(den₆, num₆)` of
`N(σ, ww'π', ww'λ'(t))`, satisfies: (i) wherever the six families are holomorphic, the
diagram commutes, and (ii) all six are holomorphic at `s`, `A₃` maps onto `E(s)(I(J, s))`,
and `N_σ(s) ≠ 0`. Maps into different presentations of the same induced space are compared as
functions on `GL_N(F)`. -/
def DiscreteSeriesSegmentDiagramFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
    ∀ (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k)),
    (∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) →
    ∀ (σ w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (s : Fin m → ℂ),
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let S₀ := segmentShape n k
    let SJ := segmentBlockShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' : (Fin m → ℂ) → Fin (permutedShape S₀ w'⁻¹).length → ℂ :=
      fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k (μ t))
    let S₂ := permutedShape (permutedShape S₀ w'⁻¹) w'
    let ρ := permutedBlocks (B := permutedShape S₀ w'⁻¹) w' π'
    let lam : (Fin m → ℂ) → Fin S₂.length → ℂ :=
      fun t => permutedParameter (B := permutedShape S₀ w'⁻¹) w' (lam' t)
    let S₃ := permutedShape S₂ w
    let wρ := permutedBlocks (B := S₂) w ρ
    let wlam : (Fin m → ℂ) → Fin S₃.length → ℂ := fun t => permutedParameter (B := S₂) w (lam t)
    let H₁ := IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := permutedShape S₀ w'⁻¹) w' π') lam'
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam
    let H₃ := IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := permutedShape S₀ w'⁻¹) (w * w') π') lam'
    let H₄ := IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := S₂) (σ * w) ρ) lam
    let H₅ := IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := permutedShape S₀ w'⁻¹) (σ * w * w') π') lam'
    let H₆ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₃) σ wρ) wlam
    (∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ → -1 < (lam' s j₁ - lam' s j₂).re) →
    (∀ (i : Fin m) (c₁ c₂ : Fin (k i + 1)), c₁ < c₂ →
      σ (segmentPosition k ⟨i, c₁⟩) < σ (segmentPosition k ⟨i, c₂⟩)) →
    (∀ i j : Fin m, i < j → -1 < (μ s i - μ s j).re) →
    ∃ E : ∀ t : Fin m → ℂ, InducedMap (B := SJ) J t (B' := S₃) wρ (wlam t),
      (∃ e : CompactChart F SJ →ₗ[ℂ] CompactChart F S₃,
        ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f)) ∧
      (∀ t, Function.Injective (E t).1) ∧
      (∀ t A₂, IsValueAt H₂ t A₂ → LinearMap.range (E t).1 = LinearMap.range A₂.1) ∧
      let HN : MeromorphicFamily (B := SJ) (B' := permutedShape S₃ σ) J
          (permutedBlocks (B := S₃) σ wρ) (fun t : Fin m → ℂ => (t : Fin SJ.length → ℂ))
          (fun t => permutedParameter (B := S₃) σ (wlam t)) → Prop :=
        fun Q => ∃ P₆, H₆ P₆ ∧ ∀ (t : Fin m → ℂ) (f : inducedKFinite (B := SJ) J t),
          P₆.den t • ((Q.num t).1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
            Q.den t •
              ((P₆.num t).1 ((E t).1 f) : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ)
      (∀ t : Fin m → ℂ, IsHolomorphicAt H₁ t → IsHolomorphicAt H₂ t → IsHolomorphicAt H₃ t →
        IsHolomorphicAt H₄ t → IsHolomorphicAt H₅ t → IsHolomorphicAt HN t →
        ∀ A₁ A₂ A₃ A₄ A₅ Aσ, IsValueAt H₁ t A₁ → IsValueAt H₂ t A₂ → IsValueAt H₃ t A₃ →
          IsValueAt H₄ t A₄ → IsValueAt H₅ t A₅ → IsValueAt HN t Aσ →
          (∀ f, (A₃.1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
              (A₂.1 (A₁.1 f) : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ)) ∧
            (∀ f, (A₅.1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
              (A₄.1 (A₁.1 f) : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ)) ∧
            ∀ f h,
              ((E t).1 h : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
                (A₂.1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) →
              (Aσ.1 h : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
                (A₄.1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ)) ∧
      IsHolomorphicAt H₁ s ∧ IsHolomorphicAt H₂ s ∧ IsHolomorphicAt H₃ s ∧
        IsHolomorphicAt H₄ s ∧ IsHolomorphicAt H₅ s ∧ IsHolomorphicAt HN s ∧
        ∀ A₃ Aσ, IsValueAt H₃ s A₃ → IsValueAt HN s Aσ →
          (∀ f, ∃ h, ((E s).1 h : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
              (A₃.1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ)) ∧
            (∀ h, ∃ f, ((E s).1 h : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
              (A₃.1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ)) ∧
            Aσ ≠ 0

/-- MW §I.8, Lemma (ii), for discrete series, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def DiscreteSeriesSegmentDiagramStatement : Prop :=
  DiscreteSeriesSegmentDiagramFor ℝ realParameterSystem ∧
    DiscreteSeriesSegmentDiagramFor ℂ complexParameterSystem

/-- MW §I.9, Proposition, for the triples `(δ_l, v_l + a, v_l + b)` of §I.11, p. 642, for the
archimedean data `S` of `F`. Let `δ_1, …, δ_q` be irreducible admissible discrete series
blocks of `GL_{N_l}(F)` (MW §I.3), `|v_l| < 1/2`, `a ∈ ℝ`, `k ∈ ℕ`, `b = a + k`, and `J_l` a
block realizing `J(δ_l, v_l + a, v_l + b)` (`IsSegmentQuotient`): an irreducible quotient of
`δ_l[v_l + b] × ⋯ × δ_l[v_l + a]`. Then the `(𝔤, K)`-module of the product
`J_1 × ⋯ × J_q` is irreducible. -/
def SegmentHeadProductIrreducibleFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (n : ℕ) (C : BlockShape n) (δ : Blocks F C) (v : Fin C.length → ℝ),
    (∀ l, (δ l).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ l) t) →
    (∀ l, |v l| < 1 / 2) →
    ∀ (a : ℝ) (k : ℕ) (J : ∀ l, Block F ((k + 1) * C.size l)),
      (∀ l, IsSegmentQuotient (J l) (δ l) k (C.positive l) rfl (v l + a)) →
      IsIrreducibleGKModule
        (inducedRep (B := scaledShape C (k + 1) k.succ_pos) J 0)
        (inducedLie (B := scaledShape C (k + 1) k.succ_pos) J 0)

/-- MW §I.9, Proposition, for the triples of §I.11, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def SegmentHeadProductIrreducibleStatement : Prop :=
  SegmentHeadProductIrreducibleFor ℝ realParameterSystem ∧
    SegmentHeadProductIrreducibleFor ℂ complexParameterSystem

/-- MW's `J(δ, a, a + k)` (§I.5, p. 612) is realized by a block, for the archimedean data `S`
of `F`: for an irreducible admissible discrete series block `δ` of `GL_d(F)` (MW §I.3),
`k ∈ ℕ` and `a ∈ ℝ`, some block `J` of `GL_{(k + 1) d}(F)` has an irreducible admissible
`(𝔤, K)`-module that is a quotient of `δ[a + k] × ⋯ × δ[a]` (`IsSegmentQuotient`). -/
def SegmentQuotientExistenceFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (d : ℕ) (hd : 0 < d) (δ : Block F d),
    δ.IsIrreducibleAdmissible → (∃ t : ℝ, IsDiscreteSeriesBlock S δ t) →
    ∀ (k : ℕ) (a : ℝ), ∃ J : Block F ((k + 1) * d), IsSegmentQuotient J δ k hd rfl a

/-- Blocks realizing `J(δ, a, a + k)` for discrete series `δ`, for `GL_N(ℝ)` and for
`GL_N(ℂ)`. -/
def SegmentQuotientExistenceStatement : Prop :=
  SegmentQuotientExistenceFor ℝ realParameterSystem ∧
    SegmentQuotientExistenceFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
