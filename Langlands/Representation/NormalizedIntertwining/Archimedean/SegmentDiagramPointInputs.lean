import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagram

/-!
# Two inputs for the archimedean segment diagram at a point

Two steps of the proof of Mœglin–Waldspurger (1989), §I.11, Proposition (ii), pp. 641–643,
for `F = ℝ` and `F = ℂ`, in the notation of
`Langlands.NormalizedIntertwining.Archimedean.SegmentDiagramAtPointFor`:

* `SegmentImageAtPointStatement`: under MW's conditions (a) and (c) at `s`, the image of every
  value of `A₂ = N(w, w'π', w'λ'(·))` at `s` lies in the image of every value of
  `A₃ = N(ww', π', λ'(·))` at `s` (pp. 641–643);
* `SegmentQuotientHolomorphyStatement`: if `σ` satisfies MW's condition (b), `A₂` is
  holomorphic everywhere, `A₁ = N(w', π', λ'(·))`, `A₃` and `A₅ = N(σww', π', λ'(·))` are
  holomorphic at `s` and the inclusion of images of the first statement holds at `s`, then
  `A₄ = N(σw, w'π', w'λ'(·))` and `N_σ` are holomorphic at `s` (the right-inverse argument of
  §I.8, p. 634, used in §I.11 (ii)).

See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

/-- MW §I.11 (ii), pp. 641–643, the inclusion of images at `s`, for the archimedean data `S`
of `F` and `ψ_c`. Let `π_i` (`i < m`) be irreducible, admissible, unitarizable, generic blocks of
`GL_{n_i + 1}(F)`, each a product of discrete series `δ_{i,l}` twisted by exponents `v_{i,l}`
with `|v_{i,l}| < 1/2` and `ε ≤ 1 - 2|v_{i,l}|`, where `ε ≤ 1`. Let `w' ∈ S_r`,
`π' = w'⁻¹ π`, `λ'(t) = w'⁻¹ λ(t)`, and let `s ∈ ℂ^m` satisfy MW's conditions
(a) `Re(λ'(s)_{j₁} - λ'(s)_{j₂}) > -ε` for `j₁ < j₂` and (c) `Re(s_i - s_j) > -ε` for
`i < j`. Then for every value `A₂` of `N(w, w'π', w'λ'(·))` at `s` and every value `A₃` of
`N(ww', π', λ'(·))` at `s`, every `A₂ g` equals some `A₃ f` as functions on `GL_N(F)`. -/
def SegmentImageAtPointFor (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) :
    Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ S.IsUnitarizable (π i) ∧ S.IsGeneric (π i)) →
    ∀ ε : ℝ, ε ≤ 1 →
    (∀ i, ∃ (C : BlockShape (n i + 1)) (δ : Blocks F C) (v : Fin C.length → ℝ),
      (∀ l, (δ l).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ l) t) ∧
        (∀ l, |v l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v l|) ∧
        IsProductPresentation (π i) C δ v) →
    ∀ (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (s : Fin m → ℂ),
    let S₀ := segmentShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' : (Fin m → ℂ) → Fin (permutedShape S₀ w'⁻¹).length → ℂ :=
      fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k t)
    let S₂ := permutedShape (permutedShape S₀ w'⁻¹) w'
    let ρ := permutedBlocks (B := permutedShape S₀ w'⁻¹) w' π'
    let lam : (Fin m → ℂ) → Fin S₂.length → ℂ :=
      fun t => permutedParameter (B := permutedShape S₀ w'⁻¹) w' (lam' t)
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam
    let H₃ := IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := permutedShape S₀ w'⁻¹) (w * w') π') lam'
    (∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ → -ε < (lam' s j₁ - lam' s j₂).re) →
    (∀ i j : Fin m, i < j → -ε < (s i - s j).re) →
    ∀ A₂ A₃, IsValueAt H₂ s A₂ → IsValueAt H₃ s A₃ →
      ∀ g, ∃ f, (A₂.1 g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
        (A₃.1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ)

/-- MW §I.11 (ii), the inclusion of images at `s`, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def SegmentImageAtPointStatement : Prop :=
  SegmentImageAtPointFor ℝ realParameterSystem ∧ SegmentImageAtPointFor ℂ complexParameterSystem

/-- MW §I.8, p. 634, and §I.11 (ii), pp. 641–643, the holomorphy of `N(σw, w'π', w'λ'(·))` and
`N_σ` at `s`, for the archimedean data `S` of `F` and `ψ_c`. With the data of
`SegmentRealizationFor` (irreducible admissible `π_i` and blocks `J_i` isomorphic to the image
`J(π_i, -b_i, b_i)`), `σ, w' ∈ S_r` and `s ∈ ℂ^m`, suppose MW's condition (b): `σ` is
increasing on the positions of each segment. Suppose also that `A₂ = N(w, w'π', w'λ'(·))` is
holomorphic at every point, that `A₁ = N(w', π', λ'(·))`, `A₃ = N(ww', π', λ'(·))` and
`A₅ = N(σww', π', λ'(·))` are holomorphic at `s`, and that every `A₂ g`, for a value `A₂` at
`s`, equals some `A₃ f`, for any value `A₃` at `s`, as functions on `GL_N(F)`. Then
`A₄ = N(σw, w'π', w'λ'(·))` is holomorphic at `s`, and so is `N_σ` for every family `E(t)` as
in `SegmentQuotientFactorizationFor`:
injective maps of `(𝔤, K)`-modules `I(J, t) → I(ww'π', ww'λ'(t))`, given by one map on the
compact charts, whose image is the image of every value of `A₂` at `t`; `N_σ` is presented by
the presentations `Q` with `den₆ • Q.num = Q.den • (num₆ ∘ E)` for a presentation
`(den₆, num₆)` of `N(σ, ww'π', ww'λ'(·))`. -/
def SegmentQuotientHolomorphyFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ J : Blocks F (segmentBlockShape n k),
    (∀ i, ∃ A, IsNormalizedValue S c
        (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
        Fin.revPerm (fun _ => π i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      IsIsomorphicToRange (J i).gkRep (J i).gkLie
        (inducedRep
          (permutedBlocks (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
            Fin.revPerm fun _ => π i)
          (permutedParameter (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
            Fin.revPerm fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)))
        (inducedLie
          (permutedBlocks (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
            Fin.revPerm fun _ => π i)
          (permutedParameter (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
            Fin.revPerm fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)))
        A.1) →
    ∀ (σ w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (s : Fin m → ℂ),
    let S₀ := segmentShape n k
    let SJ := segmentBlockShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' : (Fin m → ℂ) → Fin (permutedShape S₀ w'⁻¹).length → ℂ :=
      fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k t)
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
    (∀ (i : Fin m) (c₁ c₂ : Fin (k i + 1)), c₁ < c₂ →
      σ (segmentPosition k ⟨i, c₁⟩) < σ (segmentPosition k ⟨i, c₂⟩)) →
    (∀ t, IsHolomorphicAt H₂ t) → IsHolomorphicAt H₁ s → IsHolomorphicAt H₃ s →
    IsHolomorphicAt H₅ s →
    (∀ A₂ A₃, IsValueAt H₂ s A₂ → IsValueAt H₃ s A₃ →
      ∀ g, ∃ f, (A₂.1 g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ) =
        (A₃.1 f : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F → ℂ)) →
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

/-- MW §I.8 and §I.11 (ii), the holomorphy of `N(σw, w'π', w'λ'(·))` and `N_σ` at `s`, for
`GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def SegmentQuotientHolomorphyStatement : Prop :=
  SegmentQuotientHolomorphyFor ℝ realParameterSystem ∧
    SegmentQuotientHolomorphyFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
