import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Classification.LanglandsData
import Langlands.Representation.Unitary.Basic
import Langlands.Representation.Whittaker.GeneralLinear

/-!
# The diagram of normalized intertwining operators on segments of generic unitary blocks

Mœglin–Waldspurger (1989), §I.11, Proposition, pp. 640–643, in the notation of §I.8,
pp. 633–634. For irreducible unitary generic `π_1, …, π_m`, half-integers `b_i ≥ 0` and
`J_i = J(π_i, -b_i, b_i)`, the representation `π` has `p_i = 2 b_i + 1` consecutive copies of
each `π_i`, `λ(t)` lists the segments `(b_i + t_i, …, -b_i + t_i)`, and `w` reverses the order
inside each segment. The image of `N(w, π, λ(t))` is the induced representation
`I(J, t) = J_1[t_1] × ⋯ × J_m[t_m]`. For `σ, w' ∈ S_r` with hypotheses (a), (b), (c), the
restriction `N_σ(t)` of `N(σ, wπ, wλ(t))` to `I(J, t)` is a meromorphic family making MW's
diagram commute; all the operators of the diagram are holomorphic at `s`,
`N(ww', π', λ'(s))` maps onto `I(J, s)` and `N_σ(s) ≠ 0`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear HarmonicAnalysis

universe uF uV

variable {m : ℕ}

/-- The position `p'_i + c` (counted from `0`) of the block `c` of segment `i`, when the
segments of lengths `k_i + 1` are listed consecutively in the order of `i`. -/
def segmentPosition (k : Fin m → ℕ) : (Σ i, Fin (k i + 1)) ≃ Fin (∑ i, (k i + 1)) :=
  finSigmaFinEquiv

/-- The block shape of `π_1 ⊗ ⋯ ⊗ π_1 ⊗ ⋯ ⊗ π_m ⊗ ⋯ ⊗ π_m`, `π_i` of rank `n_i + 1` repeated
`k_i + 1` times. -/
def segmentShape (n k : Fin m → ℕ) : BlockShape (∑ i, (k i + 1) * (n i + 1)) where
  length := ∑ i, (k i + 1)
  size j := n ((segmentPosition k).symm j).1 + 1
  positive _ := Nat.succ_pos _
  sum_eq := by
    rw [← Equiv.sum_comp (segmentPosition k)]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_sigma]
    simp

/-- The block shape `((k_1 + 1)(n_1 + 1), …, (k_m + 1)(n_m + 1))` of the segment
representations `J_1, …, J_m`: block `i` is the block of `GL_N` occupied by segment `i` of
`segmentShape n k`. -/
def segmentBlockShape (n k : Fin m → ℕ) : BlockShape (∑ i, (k i + 1) * (n i + 1)) where
  length := m
  size i := (k i + 1) * (n i + 1)
  positive _ := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  sum_eq := rfl

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData) in
/-- The blocks `π_1, …, π_1, …, π_m, …, π_m` of `segmentShape n k`. -/
def segmentBlocks {n : Fin m → ℕ} (k : Fin m → ℕ)
    (π : letI := T.topology
      ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n i + 1) F.Carrier)) :
    Blocks.{uF, uV} T (segmentShape n k) :=
  fun j => π ((segmentPosition k).symm j).1

/-- MW's `λ(t)`: the parameter `k_i / 2 - c + t_i` at the block `c` of segment `i`, so that
segment `i` carries `(b_i + t_i, b_i - 1 + t_i, …, -b_i + t_i)` with `b_i = k_i / 2`. -/
def segmentParameter (k : Fin m → ℕ) (t : Fin m → ℂ) : Fin (∑ i, (k i + 1)) → ℂ :=
  fun j => (((k ((segmentPosition k).symm j).1 : ℝ) / 2 -
    (((segmentPosition k).symm j).2 : ℕ) : ℝ) : ℂ) + t ((segmentPosition k).symm j).1

/-- MW's `w`: the permutation reversing the order inside each segment. -/
def segmentReversal (k : Fin m → ℕ) : Equiv.Perm (Fin (∑ i, (k i + 1))) :=
  (segmentPosition k).symm.trans
    ((Equiv.sigmaCongrRight fun _ => Fin.revPerm).trans (segmentPosition k))

set_option maxHeartbeats 2000000 in
/-- MW §I.11, Proposition. Let `π_i` (`i < m`) be irreducible unitarizable generic
representations of `GL_{n_i + 1}(F)`, `b_i = k_i / 2`, and `ε ≤ 1` with `ε ≤ 1 - 2 |v|` for
every exponent `v` of a presentation `π_i ≅ δ_1[v_1] × ⋯ × δ_q[v_q]` (so `ε ≤ e(J)`). Let `J_i`
be isomorphic to the image `J(π_i, -b_i, b_i)` of `N(w_i, π_i[b_i] ⊗ ⋯ ⊗ π_i[-b_i], 0)`, and
`I(J, t)` the induction of `J_1[t_1] ⊗ ⋯ ⊗ J_m[t_m]`. Let `σ, w' ∈ S_r`, `s ∈ ℂ^m`,
`π' = w'⁻¹ π` and `λ'(t) = w'⁻¹ λ(t)`. The operators are `A₁ = N(w', π', λ'(t))`,
`A₂ = N(w, w'π', w'λ'(t))`, `A₃ = N(ww', π', λ'(t))`, `A₄ = N(σw, w'π', w'λ'(t))`,
`A₅ = N(σww', π', λ'(t))` and `N(σ, ww'π', ww'λ'(t))`, as families in `t ∈ ℂ^m`. Assume
(a) `Re(λ'(s)_i - λ'(s)_j) > -ε` for `i < j`, (b) `σ` increasing on each segment and
(c) `Re(s_i - s_j) > -ε` for `i < j`. Then there are injective intertwining maps
`E(t) : I(J, t) → I(ww'π', ww'λ'(t))`, given by one map on the compact charts, whose image is
the image of `A₂` wherever `A₂` has a value, such that the family
`N_σ(t) = N(σ, ww'π', ww'λ'(t)) ∘ E(t)`, presented by the presentations `Q` with
`den₆ • Q.num = Q.den • (num₆ ∘ E)` for a presentation `(den₆, num₆)` of
`N(σ, ww'π', ww'λ'(t))`, satisfies: (i) wherever the six families are holomorphic, the diagram
commutes, and (ii) all six are holomorphic at `s`, `A₃` maps onto `E(s)(I(J, s))`, and
`N_σ(s) ≠ 0`. -/
def GenericSegmentDiagramStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (m : ℕ) (n k : Fin m → ℕ)
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier)),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Whittaker.IsGeneric ψ (n i) (π i).representation ∧ IsUnitarizable (π i).representation) →
    ∀ ε : ℝ, ε ≤ 1 →
    (∀ i, letI := F.canonicalTopologicalData.topology
      ∃ (C : BlockShape (n i + 1))
        (δ : ∀ l, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (C.size l) F.Carrier))
        (v : Fin C.length → ℝ),
        (∀ l, Representation.IsIrreducible (δ l).representation ∧
          IsUnitarizable (δ l).representation ∧
          F.canonicalTopologicalData.IsSquareIntegrable (δ l).representation) ∧
        (∀ l, |v l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v l|) ∧
        Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced C δ v)) →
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
    (∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ → -ε < (lam' s j₁ - lam' s j₂).re) →
    (∀ (i : Fin m) (c₁ c₂ : Fin (k i + 1)), c₁ < c₂ →
      σ (segmentPosition k ⟨i, c₁⟩) < σ (segmentPosition k ⟨i, c₂⟩)) →
    (∀ i j : Fin m, i < j → -ε < (s i - s j).re) →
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

end Langlands.NormalizedIntertwining
