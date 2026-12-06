import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagram

/-!
# Inputs of the archimedean diagram of normalized operators on segments

Three parts of Mœglin–Waldspurger (1989), §I.8, pp. 633–634, and §I.11, Proposition,
pp. 640–643, for `F = ℝ` and `F = ℂ`, in the notation of
`Langlands.NormalizedIntertwining.Archimedean.SegmentDiagramFor`:

* `SegmentRealizationStatement`: `I(J, t)` is realized, for every `t`, as the image of
  `N(w, w'π', w'λ'(t))`, a family holomorphic at every `t` (§I.8, p. 633; §I.11, p. 640);
* `SegmentQuotientFactorizationStatement`: for every such realization `E`, the family
  `N_σ(t) = N(σ, ww'π', ww'λ'(t)) ∘ E(t)` satisfies `N_σ(t) ∘ E(t)⁻¹ N(w, w'π', w'λ'(t)) =
  N(σw, w'π', w'λ'(t))` wherever the three families are holomorphic (§I.11 (i), from §I.1 (1));
* `SegmentDiagramAtPointStatement`: under MW's conditions (a), (b), (c) at `s`, the operators
  `N(ww', π', λ'(s))` and `N(w, w'π', w'λ'(s))` have the same image, and `N(σw, w'π', ·)`
  and `N_σ` are holomorphic at `s` (§I.11 (ii), pp. 641–643).

See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

/-- MW §I.8, p. 633, and §I.11, p. 640, for the archimedean data `S` of `F` and `ψ_c`. Let
`π_i` (`i < m`) be irreducible admissible blocks of `GL_{n_i + 1}(F)`, `b_i = k_i / 2`, and
`J_i` isomorphic to the image `J(π_i, -b_i, b_i)` of `N(w_i, π_i[b_i] ⊗ ⋯ ⊗ π_i[-b_i], 0)`
(`IsIsomorphicToRange`). Let `w' ∈ S_r`, `π' = w'⁻¹ π`, `λ'(t) = w'⁻¹ λ(t)`. Then
`N(w, w'π', w'λ'(t))`, as a family in `t ∈ ℂ^m`, is holomorphic at every `t`, and there are
injective maps of `(𝔤, K)`-modules `E(t) : I(J, t) → I(ww'π', ww'λ'(t))`, given by one map on
the compact charts, whose image is the image of every value of `N(w, w'π', w'λ'(t))`. -/
def SegmentRealizationFor (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) :
    Prop :=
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
    ∀ w' : Equiv.Perm (Fin (∑ i, (k i + 1))),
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
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam
    (∀ t, IsHolomorphicAt H₂ t) ∧
    ∃ E : ∀ t : Fin m → ℂ, InducedMap (B := SJ) J t (B' := S₃) wρ (wlam t),
      (∃ e : CompactChart F SJ →ₗ[ℂ] CompactChart F S₃,
        ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f)) ∧
      (∀ t, Function.Injective (E t).1) ∧
      (∀ t A₂, IsValueAt H₂ t A₂ → LinearMap.range (E t).1 = LinearMap.range A₂.1)

/-- MW §I.8 and §I.11 realization, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def SegmentRealizationStatement : Prop :=
  SegmentRealizationFor ℝ realParameterSystem ∧ SegmentRealizationFor ℂ complexParameterSystem

/-- MW §I.11 (i), the square through `N_σ`, for the archimedean data `S` of `F` and `ψ_c`.
With the data of `SegmentRealizationFor` and `σ, w' ∈ S_r`, let `E(t)` be any injective maps
of `(𝔤, K)`-modules `I(J, t) → I(ww'π', ww'λ'(t))`, given by one map on the compact charts,
whose image is the image of every value of `A₂ = N(w, w'π', w'λ'(t))`, and let `N_σ(t)` be
presented by the presentations `Q` with `den₆ • Q.num = Q.den • (num₆ ∘ E)` for a
presentation `(den₆, num₆)` of `N(σ, ww'π', ww'λ'(t))`. At every `t` at which `A₂`,
`A₄ = N(σw, w'π', w'λ'(t))` and `N_σ` are holomorphic, their values satisfy
`N_σ(t) h = A₄ f` whenever `E(t) h = A₂ f`, as functions on `GL_N(F)`. -/
def SegmentQuotientFactorizationFor (F : Type) [RCLike F] [MeasurableSpace F]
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
    ∀ (σ w' : Equiv.Perm (Fin (∑ i, (k i + 1)))),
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

/-- MW §I.11 (i), the square through `N_σ`, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def SegmentQuotientFactorizationStatement : Prop :=
  SegmentQuotientFactorizationFor ℝ realParameterSystem ∧
    SegmentQuotientFactorizationFor ℂ complexParameterSystem

/-- MW §I.11 (ii), pp. 641–643, for the archimedean data `S` of `F` and `ψ_c`: the image of
`N(ww', π', λ'(s))` and the holomorphy of `N(σw, w'π', w'λ'(t))` and `N_σ` at `s`. With the
hypotheses of `SegmentDiagramFor` (irreducible, admissible, unitarizable, generic `π_i` with
presentations by discrete series twisted by `|v| < 1/2`, `ε ≤ 1 - 2|v|`, `ε ≤ 1`, and the
blocks `J_i`) and MW's conditions (a), (b), (c) at `s`: every value of
`A₃ = N(ww', π', λ'(·))` at `s` and every value of `A₂ = N(w, w'π', w'λ'(·))` at `s` have the
same image, as functions on `GL_N(F)`; and for every family `E(t)` as in
`SegmentQuotientFactorizationFor`, `A₄ = N(σw, w'π', w'λ'(·))` and `N_σ` are holomorphic at
`s`. -/
def SegmentDiagramAtPointFor (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) :
    Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ S.IsUnitarizable (π i) ∧ S.IsGeneric (π i)) →
    ∀ ε : ℝ, ε ≤ 1 →
    (∀ i, ∃ (C : BlockShape (n i + 1)) (δ : Blocks F C) (v : Fin C.length → ℝ),
      (∀ l, (δ l).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ l) t) ∧
        (∀ l, |v l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v l|) ∧
        IsProductPresentation (π i) C δ v) →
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
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam
    let H₃ := IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := permutedShape S₀ w'⁻¹) (w * w') π') lam'
    let H₄ := IsRestrictedPresentation
      (IsNormalizedPresentation S c (B := S₂) (σ * w) ρ) lam
    let H₆ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₃) σ wρ) wlam
    (∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ → -ε < (lam' s j₁ - lam' s j₂).re) →
    (∀ (i : Fin m) (c₁ c₂ : Fin (k i + 1)), c₁ < c₂ →
      σ (segmentPosition k ⟨i, c₁⟩) < σ (segmentPosition k ⟨i, c₂⟩)) →
    (∀ i j : Fin m, i < j → -ε < (s i - s j).re) →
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

/-- MW §I.11 (ii) at the point `s`, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def SegmentDiagramAtPointStatement : Prop :=
  SegmentDiagramAtPointFor ℝ realParameterSystem ∧
    SegmentDiagramAtPointFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
