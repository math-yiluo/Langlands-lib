import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Classification.LanglandsData
import Langlands.Representation.Unitary.Basic
import Langlands.Representation.Whittaker.GeneralLinear

/-!
# Images of longest intertwining operators on segments of a generic unitary representation

Mœglin–Waldspurger (1989), §I.11, p. 640, the assertions before the Proposition. Let `π` be
an irreducible unitary generic representation, `π ≅ δ_1[v_1] × ⋯ × δ_q[v_q]`, `[a, b]` a real
segment with `b - a ∈ ℕ`, `p = b - a + 1` and `w` the longest element of `S_p`. Then
`N(w, π[b] ⊗ ⋯ ⊗ π[a], 0)` is defined, and its image `J(π, a, b)` is irreducible and
isomorphic to `J(δ_1, v_1 + a, v_1 + b) × ⋯ × J(δ_q, v_q + a, v_q + b)`. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear HarmonicAnalysis

universe uF uV

/-- The block shape `(r N_1, …, r N_q)` of `r n`, for a shape `(N_1, …, N_q)` of `n`. -/
def scaledShape {n : ℕ} (C : BlockShape n) (r : ℕ) (hr : 0 < r) : BlockShape (r * n) where
  length := C.length
  size l := r * C.size l
  positive l := Nat.mul_pos hr (C.positive l)
  sum_eq := by rw [← Finset.mul_sum, C.sum_eq]

/-- MW §I.11, before the Proposition. Let `π` be an irreducible unitarizable generic
representation of `GL_{n+1}(F)`, isomorphic to `δ_1[v_1] × ⋯ × δ_q[v_q]` with `δ_l`
irreducible, unitarizable and square-integrable, `v_1 ≥ ⋯ ≥ v_q` and `|v_l| < 1/2`. Let
`a ∈ ℝ`, `k ∈ ℕ`, `b = a + k`, and let `w` reverse the `k + 1` blocks of
`π ⊗ ⋯ ⊗ π` with parameter `(b, b - 1, …, a)`. Then `N(w, ·, ·)` is holomorphic there, and the
image of its value is irreducible and isomorphic to `J_1 × ⋯ × J_q` for any irreducible
heads `J_l = J(δ_l, v_l + a, v_l + b)` of `δ_l[v_l + b] × ⋯ × δ_l[v_l + a]`. -/
def GenericSegmentImageStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ) (n : ℕ)
    (π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n + 1) F.Carrier)),
    (letI := F.canonicalTopologicalData.topology; Whittaker.IsGeneric ψ n π.representation) →
    (letI := F.canonicalTopologicalData.topology; IsUnitarizable π.representation) →
    ∀ (C : BlockShape (n + 1))
      (δ : letI := F.canonicalTopologicalData.topology
        ∀ l, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (C.size l) F.Carrier))
      (v : Fin C.length → ℝ),
      (∀ l, letI := F.canonicalTopologicalData.topology
        Representation.IsIrreducible (δ l).representation ∧
          IsUnitarizable (δ l).representation ∧
          F.canonicalTopologicalData.IsSquareIntegrable (δ l).representation) →
      Antitone v → (∀ l, |v l| < 1 / 2) →
      Nonempty (π ≅ F.canonicalTopologicalData.twistedProductInduced C δ v) →
      ∀ (a : ℝ) (k : ℕ),
        IsNormalizedHolomorphicAt F ψ ν (B := BlockShape.uniform (k + 1) (n + 1) n.succ_pos)
            Fin.revPerm (fun _ => π) (fun j => ((a + k - j : ℝ) : ℂ)) ∧
          ∀ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform (k + 1) (n + 1) n.succ_pos)
              Fin.revPerm (fun _ => π) (fun j => ((a + k - j : ℝ) : ℂ)) A →
            letI := F.canonicalTopologicalData.topology
            Representation.IsIrreducible A.range.toRepresentation ∧
              ∀ J : ∀ l, SmoothRep.{0, uF, max uF uV} ℂ
                  (GeneralLinear ((k + 1) * C.size l) F.Carrier),
                (∀ l, Classification.IsIrreducibleHead
                  (F.canonicalTopologicalData.twistedProductInduced
                    (BlockShape.uniform (k + 1) (C.size l) (C.positive l)) (fun _ => δ l)
                    (fun j => v l + a + k - j)).representation
                  (J l).representation) →
                Nonempty (A.range.toRepresentation.Equiv
                  ((F.canonicalTopologicalData.normalizedProductInductionFunctor
                    (scaledShape C (k + 1) k.succ_pos)).obj J).representation)

end Langlands.NormalizedIntertwining
