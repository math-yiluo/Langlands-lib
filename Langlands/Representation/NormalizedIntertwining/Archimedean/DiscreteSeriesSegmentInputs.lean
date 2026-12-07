import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagram

/-!
# Inputs of the archimedean diagram of normalized operators on discrete series segments

Four parts of Mœglin–Waldspurger (1989), §I.8, pp. 633–638, and §I.10, pp. 639–640, for
`F = ℝ` and `F = ℂ`, for irreducible admissible discrete series blocks `π_i` and blocks `J_i`
realizing `J(π_i, x_i, x_i + k_i)` at arbitrary real positions `x_i`, in the notation of
`Langlands.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentDiagramFor`:

* `DiscreteSeriesHolomorphyStatement`: Proposition I.10 for discrete series blocks, where
  `e(π_j) = 1`: if `Re(s_i - s_j) > -1` for all `i < j`, then `N(σ, π, ·)` is holomorphic at
  `s` and its value there is nonzero;
* `DiscreteSeriesSegmentRealizationStatement`: `I(J, t)` is realized, for every `t`, as the
  image of `N(w, w'π', w'λ'(t))`, a family holomorphic at every `t` (§I.8, p. 633);
* `DiscreteSeriesSegmentQuotientFactorizationStatement`: for every such realization `E`, the
  family `N_σ(t) = N(σ, ww'π', ww'λ'(t)) ∘ E(t)` satisfies
  `N_σ(t) ∘ E(t)⁻¹ N(w, w'π', w'λ'(t)) = N(σw, w'π', w'λ'(t))` wherever the three families
  are holomorphic (§I.8 (i), from §I.1 (1));
* `DiscreteSeriesSegmentDiagramAtPointStatement`: under conditions (a), (b), (c) at `s`, the
  operators `N(ww', π', λ'(s))` and `N(w, w'π', w'λ'(s))` have the same image, and
  `N(σw, w'π', ·)` and `N_σ` are holomorphic at `s` (§I.8 (ii), pp. 634–638, with hypothesis
  (P) obtained as in §I.10, p. 639).

See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

/-- MW Proposition I.10 for discrete series blocks, for the archimedean data `S` of `F`. Let
every block `δ_j` be an irreducible admissible discrete series (MW §I.3), so that
`e(δ_j) = 1`. If `Re(s_i - s_j) > -1` for all `i < j`, then `N(σ, δ, ·)` for `ψ_a` is
holomorphic at `s` and its value there is nonzero. -/
def DiscreteSeriesHolomorphyFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (δ : Blocks F B),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ i j : Fin B.length, i < j → -1 < (s i - s j).re) →
        IsNormalizedHolomorphicAt S a σ δ s ∧
          ∀ A, IsNormalizedValue S a σ δ s A → A ≠ 0

/-- MW Proposition I.10 for discrete series blocks, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def DiscreteSeriesHolomorphyStatement : Prop :=
  DiscreteSeriesHolomorphyFor ℝ realParameterSystem ∧
    DiscreteSeriesHolomorphyFor ℂ complexParameterSystem

/-- MW §I.8, p. 633, for the archimedean data `S` of `F` and `ψ_c`, for discrete series and
segments at arbitrary real positions. Let `π_i` (`i < m`) be irreducible admissible discrete
series blocks of `GL_{n_i + 1}(F)`, `x_i ∈ ℝ`, and `J_i` a block realizing
`J(π_i, x_i, x_i + k_i)` (`IsSegmentQuotient`). With `μ(t)_i = t_i + x_i + k_i / 2`, let
`λ(t)` list the segments `(k_i / 2 + μ(t)_i, …, -k_i / 2 + μ(t)_i)`. Let `w' ∈ S_r`,
`π' = w'⁻¹ π`, `λ'(t) = w'⁻¹ λ(t)`. Then `N(w, w'π', w'λ'(t))`, as a family in `t ∈ ℂ^m`, is
holomorphic at every `t`, and there are injective maps of `(𝔤, K)`-modules
`E(t) : I(J, t) → I(ww'π', ww'λ'(t))`, given by one map on the compact charts, whose image is
the image of every value of `N(w, w'π', w'λ'(t))`. -/
def DiscreteSeriesSegmentRealizationFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
    ∀ (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k)),
    (∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) →
    ∀ w' : Equiv.Perm (Fin (∑ i, (k i + 1))),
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
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam
    (∀ t, IsHolomorphicAt H₂ t) ∧
    ∃ E : ∀ t : Fin m → ℂ, InducedMap (B := SJ) J t (B' := S₃) wρ (wlam t),
      (∃ e : CompactChart F SJ →ₗ[ℂ] CompactChart F S₃,
        ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f)) ∧
      (∀ t, Function.Injective (E t).1) ∧
      (∀ t A₂, IsValueAt H₂ t A₂ → LinearMap.range (E t).1 = LinearMap.range A₂.1)

/-- MW §I.8 realization for discrete series, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def DiscreteSeriesSegmentRealizationStatement : Prop :=
  DiscreteSeriesSegmentRealizationFor ℝ realParameterSystem ∧
    DiscreteSeriesSegmentRealizationFor ℂ complexParameterSystem

/-- MW §I.8 (i), the square through `N_σ`, for the archimedean data `S` of `F` and `ψ_c`, for
discrete series. With the data of `DiscreteSeriesSegmentRealizationFor` and `σ, w' ∈ S_r`, let
`E(t)` be any injective maps of `(𝔤, K)`-modules `I(J, t) → I(ww'π', ww'λ'(t))`, given by one
map on the compact charts, whose image is the image of every value of
`A₂ = N(w, w'π', w'λ'(t))`, and let `N_σ(t)` be presented by the presentations `Q` with
`den₆ • Q.num = Q.den • (num₆ ∘ E)` for a presentation `(den₆, num₆)` of
`N(σ, ww'π', ww'λ'(t))`. At every `t` at which `A₂`, `A₄ = N(σw, w'π', w'λ'(t))` and `N_σ`
are holomorphic, their values satisfy `N_σ(t) h = A₄ f` whenever `E(t) h = A₂ f`, as functions
on `GL_N(F)`. -/
def DiscreteSeriesSegmentQuotientFactorizationFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
    ∀ (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k)),
    (∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) →
    ∀ (σ w' : Equiv.Perm (Fin (∑ i, (k i + 1)))),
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
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam
    let H₄ := IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := S₂) (σ * w) ρ) lam
    let H₆ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₃) σ wρ) wlam
    ∀ E : ∀ t : Fin m → ℂ, InducedMap (B := SJ) J t (B' := S₃) wρ (wlam t),
      (∃ e : CompactChart F SJ →ₗ[ℂ] CompactChart F S₃,
        ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f)) →
      (∀ t, Function.Injective (E t).1) →
      (∀ t A₂, IsValueAt H₂ t A₂ → LinearMap.range (E t).1 = LinearMap.range A₂.1) →
      let HN : MeromorphicFamily (B := SJ) (B' := permutedShape S₃ σ) J
          (permutedBlocks (B := S₃) σ wρ) (fun t : Fin m → ℂ => (t : Fin SJ.length → ℂ))
          (fun t => permutedParameter (B := S₃) σ (wlam t)) → Prop :=
        fun Q => ∃ P₆, H₆ P₆ ∧ ∀ (t : Fin m → ℂ) (f : inducedKFinite (B := SJ) J t),
          P₆.den t • ((Q.num t).1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
            Q.den t •
              ((P₆.num t).1 ((E t).1 f) : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ)
      ∀ t : Fin m → ℂ, IsHolomorphicAt H₂ t → IsHolomorphicAt H₄ t → IsHolomorphicAt HN t →
        ∀ A₂ A₄ Aσ, IsValueAt H₂ t A₂ → IsValueAt H₄ t A₄ → IsValueAt HN t Aσ →
          ∀ f h,
            ((E t).1 h : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
              (A₂.1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) →
            (Aσ.1 h : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
              (A₄.1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ)

/-- MW §I.8 (i), the square through `N_σ`, for discrete series, for `GL_N(ℝ)` and for
`GL_N(ℂ)`. -/
def DiscreteSeriesSegmentQuotientFactorizationStatement : Prop :=
  DiscreteSeriesSegmentQuotientFactorizationFor ℝ realParameterSystem ∧
    DiscreteSeriesSegmentQuotientFactorizationFor ℂ complexParameterSystem

/-- MW §I.8 (ii), pp. 634–638, with hypothesis (P) obtained from (a) and (c) as in §I.10,
p. 639, for the archimedean data `S` of `F` and `ψ_c`, for discrete series: the image of
`N(ww', π', λ'(s))` and the holomorphy of `N(σw, w'π', w'λ'(t))` and `N_σ` at `s`. With the
hypotheses of `DiscreteSeriesSegmentDiagramFor` (irreducible admissible discrete series `π_i`,
`x_i ∈ ℝ` and blocks `J_i` realizing `J(π_i, x_i, x_i + k_i)`) and the conditions (a)
`Re(λ'(s)_i - λ'(s)_j) > -1` for `i < j`, (b) `σ` increasing on each segment and (c)
`Re(μ(s)_i - μ(s)_j) > -1` for `i < j`: every value of `A₃ = N(ww', π', λ'(·))` at `s` and
every value of `A₂ = N(w, w'π', w'λ'(·))` at `s` have the same image, as functions on
`GL_N(F)`; and for every family `E(t)` as in `DiscreteSeriesSegmentQuotientFactorizationFor`,
`A₄ = N(σw, w'π', w'λ'(·))` and `N_σ` are holomorphic at `s`. -/
def DiscreteSeriesSegmentDiagramAtPointFor (F : Type) [RCLike F] [MeasurableSpace F]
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
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam
    let H₃ := IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := permutedShape S₀ w'⁻¹) (w * w') π') lam'
    let H₄ := IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := S₂) (σ * w) ρ) lam
    let H₆ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₃) σ wρ) wlam
    (∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ → -1 < (lam' s j₁ - lam' s j₂).re) →
    (∀ (i : Fin m) (c₁ c₂ : Fin (k i + 1)), c₁ < c₂ →
      σ (segmentPosition k ⟨i, c₁⟩) < σ (segmentPosition k ⟨i, c₂⟩)) →
    (∀ i j : Fin m, i < j → -1 < (μ s i - μ s j).re) →
    (∀ A₂ A₃, IsValueAt H₂ s A₂ → IsValueAt H₃ s A₃ →
      (∀ f, ∃ g, (A₂.1 g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
          (A₃.1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ)) ∧
        (∀ g, ∃ f, (A₂.1 g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
          (A₃.1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ))) ∧
    IsHolomorphicAt H₄ s ∧
    ∀ E : ∀ t : Fin m → ℂ, InducedMap (B := SJ) J t (B' := S₃) wρ (wlam t),
      (∃ e : CompactChart F SJ →ₗ[ℂ] CompactChart F S₃,
        ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f)) →
      (∀ t, Function.Injective (E t).1) →
      (∀ t A₂, IsValueAt H₂ t A₂ → LinearMap.range (E t).1 = LinearMap.range A₂.1) →
      IsHolomorphicAt (fun Q : MeromorphicFamily (B := SJ) (B' := permutedShape S₃ σ) J
          (permutedBlocks (B := S₃) σ wρ) (fun t : Fin m → ℂ => (t : Fin SJ.length → ℂ))
          (fun t => permutedParameter (B := S₃) σ (wlam t)) =>
        ∃ P₆, H₆ P₆ ∧ ∀ (t : Fin m → ℂ) (f : inducedKFinite (B := SJ) J t),
          P₆.den t • ((Q.num t).1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
            Q.den t •
              ((P₆.num t).1 ((E t).1 f) : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ))
        s

/-- MW §I.8 (ii) at the point `s`, for discrete series, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def DiscreteSeriesSegmentDiagramAtPointStatement : Prop :=
  DiscreteSeriesSegmentDiagramAtPointFor ℝ realParameterSystem ∧
    DiscreteSeriesSegmentDiagramAtPointFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
