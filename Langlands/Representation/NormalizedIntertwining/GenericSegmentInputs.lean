import Langlands.Representation.NormalizedIntertwining.SegmentDiagram
import Langlands.Representation.NormalizedIntertwining.GenericSegmentImage

/-!
# Inputs of MW §I.11: Lemma I.8 for square-integrable blocks and Proposition I.9

Mœglin–Waldspurger (1989), §I.8, Lemma (ii), p. 634, in the form used in §I.10 and §I.11,
pp. 639–643, and §I.9, Proposition, p. 638, in the special case used in §I.11, p. 642.
`SquareIntegrableSegmentDiagramStatement` is the diagram of `GenericSegmentDiagramStatement`
for irreducible unitarizable square-integrable blocks `π_i`, with `ε = 1`.
`SegmentHeadProductIrreducibleStatement` is the irreducibility of
`J(δ_1, v_1 + a, v_1 + b) × ⋯ × J(δ_q, v_q + a, v_q + b)` for square-integrable `δ_l` and
`|v_l| < 1/2`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear HarmonicAnalysis

universe uF uV

set_option maxHeartbeats 2000000 in
/-- MW §I.8, Lemma (ii), with hypothesis (P) obtained from (a) and (c) as in §I.10, p. 639.
Let `π_i` (`i < m`) be irreducible unitarizable square-integrable representations of
`GL_{n_i + 1}(F)`, `b_i = k_i / 2`, `J_i` isomorphic to the image `J(π_i, -b_i, b_i)` of
`N(w_i, π_i[b_i] ⊗ ⋯ ⊗ π_i[-b_i], 0)`, and `σ, w' ∈ S_r`, `s ∈ ℂ^m` with
(a) `Re(λ'(s)_i - λ'(s)_j) > -1` for `i < j`, (b) `σ` increasing on each segment and
(c) `Re(s_i - s_j) > -1` for `i < j`. Then the conclusions of
`GenericSegmentDiagramStatement` hold: there are injective intertwining maps
`E(t) : I(J, t) → I(ww'π', ww'λ'(t))`, given by one map on the compact charts, with the image
of `N(w, w'π', w'λ'(t))` wherever it has a value, such that `N_σ(t) = N(σ, ww'π', ww'λ'(t)) ∘ E(t)`
makes the diagram commute wherever the six families are holomorphic, all six are
holomorphic at `s`, `N(ww', π', λ'(s))` maps onto `E(s)(I(J, s))` and `N_σ(s) ≠ 0`. -/
def SquareIntegrableSegmentDiagramStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (m : ℕ) (n k : Fin m → ℕ)
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier)),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ IsUnitarizable (π i).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π i).representation) →
    ∀ (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData (segmentBlockShape n k)),
    (∀ i, ∃ A, IsNormalizedValue F ψ ν
        (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
        Fin.revPerm (fun _ => π i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv (J i).representation)) →
    ∀ (σ w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (s : Fin m → ℂ),
    let S := segmentShape n k
    let SJ := segmentBlockShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := S) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)
    let lam' : (Fin m → ℂ) → Fin (permutedShape S w'⁻¹).length → ℂ :=
      fun t => permutedParameter (B := S) w'⁻¹ (segmentParameter k t)
    let S₂ := permutedShape (permutedShape S w'⁻¹) w'
    let ρ := permutedBlocks (B := permutedShape S w'⁻¹) w' π'
    let lam : (Fin m → ℂ) → Fin S₂.length → ℂ :=
      fun t => permutedParameter (B := permutedShape S w'⁻¹) w' (lam' t)
    let S₃ := permutedShape S₂ w
    let wρ := permutedBlocks (B := S₂) w ρ
    let wlam : (Fin m → ℂ) → Fin S₃.length → ℂ := fun t => permutedParameter (B := S₂) w (lam t)
    let H₁ := IsRestrictedPresentation
      (IsNormalizedPresentation F ψ ν (B := permutedShape S w'⁻¹) w' π') lam'
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (B := S₂) w ρ) lam
    let H₃ := IsRestrictedPresentation
      (IsNormalizedPresentation F ψ ν (B := permutedShape S w'⁻¹) (w * w') π') lam'
    let H₄ := IsRestrictedPresentation
      (IsNormalizedPresentation F ψ ν (B := S₂) (σ * w) ρ) lam
    let H₅ := IsRestrictedPresentation
      (IsNormalizedPresentation F ψ ν (B := permutedShape S w'⁻¹) (σ * w * w') π') lam'
    let H₆ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (B := S₃) σ wρ) wlam
    (∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ → -1 < (lam' s j₁ - lam' s j₂).re) →
    (∀ (i : Fin m) (c₁ c₂ : Fin (k i + 1)), c₁ < c₂ →
      σ (segmentPosition k ⟨i, c₁⟩) < σ (segmentPosition k ⟨i, c₂⟩)) →
    (∀ i j : Fin m, i < j → -1 < (s i - s j).re) →
    ∃ E : ∀ t : Fin m → ℂ, InducedMap F.canonicalTopologicalData SJ J t (B' := S₃) wρ (wlam t),
      (∃ e : CompactChart F.canonicalTopologicalData SJ J →ₗ[ℂ]
          CompactChart F.canonicalTopologicalData S₃ wρ,
        ∀ t f, compactRestriction (E t f) = e (compactRestriction f)) ∧
      (∀ t, Function.Injective (E t)) ∧
      (∀ t A₂, IsValueAt H₂ t A₂ →
        letI := F.canonicalTopologicalData.topology
        (E t).range = A₂.range) ∧
      let HN : RationalFamily (B := SJ) (B' := permutedShape S₃ σ) J
          (permutedBlocks (B := S₃) σ wρ) (fun t : Fin m → ℂ => (t : Fin SJ.length → ℂ))
          (fun t => permutedParameter (B := S₃) σ (wlam t)) → Prop :=
        fun Q => ∃ P₆, H₆ P₆ ∧ ∀ (t : Fin m → ℂ) (f : induced F.canonicalTopologicalData SJ J t)
          (g : GeneralLinear (∑ i, (k i + 1) * (n i + 1)) F.Carrier),
          P₆.denAt t • inducedEval (Q.num t f) g =
          Q.denAt t • inducedEval (P₆.num t (E t f)) g
      (∀ t : Fin m → ℂ, IsHolomorphicAt H₁ t → IsHolomorphicAt H₂ t → IsHolomorphicAt H₃ t →
        IsHolomorphicAt H₄ t → IsHolomorphicAt H₅ t → IsHolomorphicAt HN t →
        ∀ A₁ A₂ A₃ A₄ A₅ Aσ, IsValueAt H₁ t A₁ → IsValueAt H₂ t A₂ → IsValueAt H₃ t A₃ →
          IsValueAt H₄ t A₄ → IsValueAt H₅ t A₅ → IsValueAt HN t Aσ →
          (∀ f g, inducedEval (A₃ f) g = inducedEval (A₂ (A₁ f)) g) ∧
            (∀ f g, inducedEval (A₅ f) g = inducedEval (A₄ (A₁ f)) g) ∧
            ∀ f h, E t h = A₂ f → ∀ g, inducedEval (Aσ h) g = inducedEval (A₄ f) g) ∧
      IsHolomorphicAt H₁ s ∧ IsHolomorphicAt H₂ s ∧ IsHolomorphicAt H₃ s ∧
        IsHolomorphicAt H₄ s ∧ IsHolomorphicAt H₅ s ∧ IsHolomorphicAt HN s ∧
        ∀ A₃ Aσ, IsValueAt H₃ s A₃ → IsValueAt HN s Aσ →
          (∀ f, ∃ h, ∀ g, inducedEval (E s h) g = inducedEval (A₃ f) g) ∧
            (∀ h, ∃ f, ∀ g, inducedEval (E s h) g = inducedEval (A₃ f) g) ∧
            Aσ ≠ 0

/-- MW §I.9, Proposition, for the triples `(δ_l, v_l + a, v_l + b)` of §I.11, p. 642. Let
`δ_1, …, δ_q` be irreducible unitarizable square-integrable representations of
`GL_{N_l}(F)`, `|v_l| < 1/2`, `a ∈ ℝ`, `k ∈ ℕ`, `b = a + k`, and `J_l` an irreducible head
of `δ_l[v_l + b] × ⋯ × δ_l[v_l + a]`. Then the product `J_1 × ⋯ × J_q` is irreducible. -/
def SegmentHeadProductIrreducibleStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ) (C : BlockShape n)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ l, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (C.size l) F.Carrier))
    (v : Fin C.length → ℝ),
    (∀ l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ l).representation ∧
        IsUnitarizable (δ l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ l).representation) →
    (∀ l, |v l| < 1 / 2) →
    ∀ (a : ℝ) (k : ℕ)
      (J : letI := F.canonicalTopologicalData.topology
        ∀ l, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * C.size l) F.Carrier)),
      (∀ l, letI := F.canonicalTopologicalData.topology
        Classification.IsIrreducibleHead
          (F.canonicalTopologicalData.twistedProductInduced
            (BlockShape.uniform (k + 1) (C.size l) (C.positive l)) (fun _ => δ l)
            (fun j => v l + a + k - j)).representation
          (J l).representation) →
      letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible
        ((F.canonicalTopologicalData.normalizedProductInductionFunctor
          (scaledShape C (k + 1) k.succ_pos)).obj J).representation

end Langlands.NormalizedIntertwining
