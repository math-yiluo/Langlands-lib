import Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations
import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized
import Langlands.Representation.NormalizedIntertwining.GenericSegmentImage

/-!
# Images of longest archimedean intertwining operators on segments of a generic unitary block

Mœglin–Waldspurger (1989), §I.11, p. 640, the assertions before the Proposition, for
`F = ℝ` and `F = ℂ`. Let `π` be an irreducible unitary generic representation of
`GL_{n+1}(F)`, `π ≅ δ_1[v_1] × ⋯ × δ_q[v_q]`, `[a, b]` a real segment with `b - a ∈ ℕ` and
`w` the longest element of `S_{b-a+1}`. Then `N(w, π[b] ⊗ ⋯ ⊗ π[a], 0)` is defined, and
its image `J(π, a, b)` is irreducible and isomorphic to
`J(δ_1, v_1 + a, v_1 + b) × ⋯ × J(δ_q, v_q + a, v_q + b)`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

/-- MW §I.11, before the Proposition, for the archimedean data `S` of `F`. Let `π` be an
irreducible, admissible, unitarizable and generic block of `GL_{n+1}(F)`, isomorphic to
`δ_1[v_1] × ⋯ × δ_q[v_q]` (`IsProductPresentation`) with irreducible admissible discrete
series `δ_l`, `v_1 ≥ ⋯ ≥ v_q` and `|v_l| < 1/2`. Let `a ∈ ℝ`, `k ∈ ℕ`, `b = a + k`, and let
`w` reverse the `k + 1` blocks of `π ⊗ ⋯ ⊗ π` with parameter `(b, b - 1, …, a)`. Then
`N(w, ·, ·)` for `ψ_c` (`c ∈ Fˣ`) is holomorphic there. There exist blocks `J_l` realizing
`J(δ_l, v_l + a, v_l + b)` (`IsSegmentQuotient`). The image of each regular value is
irreducible and isomorphic as a `(𝔤, K)`-module to `J_1 × ⋯ × J_q` for every such family. -/
def GenericSegmentImageFor (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) :
    Prop :=
  ∀ (c : Fˣ) (n : ℕ) (π : Block F (n + 1)),
    π.IsIrreducibleAdmissible → S.IsUnitarizable π → S.IsGeneric π →
    ∀ (C : BlockShape (n + 1)) (δ : Blocks F C) (v : Fin C.length → ℝ),
      (∀ l, (δ l).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ l) t) →
      Antitone v → (∀ l, |v l| < 1 / 2) →
      IsProductPresentation π C δ v →
      ∀ (a : ℝ) (k : ℕ),
        IsNormalizedHolomorphicAt S c (B := BlockShape.uniform (k + 1) (n + 1) n.succ_pos)
            Fin.revPerm (fun _ => π) (fun j => ((a + k - j : ℝ) : ℂ)) ∧
          (∃ J : ∀ l, Block F ((k + 1) * C.size l),
            ∀ l, IsSegmentQuotient (J l) (δ l) k (C.positive l) rfl (v l + a)) ∧
          ∀ A, IsNormalizedValue S c (B := BlockShape.uniform (k + 1) (n + 1) n.succ_pos)
              Fin.revPerm (fun _ => π) (fun j => ((a + k - j : ℝ) : ℂ)) A →
            HasIrreducibleImage
                (inducedRep (B := BlockShape.uniform (k + 1) (n + 1) n.succ_pos) (fun _ => π)
                  (fun j => ((a + k - j : ℝ) : ℂ)))
                (inducedLie (B := BlockShape.uniform (k + 1) (n + 1) n.succ_pos) (fun _ => π)
                  (fun j => ((a + k - j : ℝ) : ℂ)))
                A.1 ∧
              ∀ J : ∀ l, Block F ((k + 1) * C.size l),
                (∀ l, IsSegmentQuotient (J l) (δ l) k (C.positive l) rfl (v l + a)) →
                IsIsomorphicToRange
                  (inducedRep (B := scaledShape C (k + 1) k.succ_pos) J 0)
                  (inducedLie (B := scaledShape C (k + 1) k.succ_pos) J 0)
                  (inducedRep
                    (permutedBlocks (B := BlockShape.uniform (k + 1) (n + 1) n.succ_pos)
                      Fin.revPerm fun _ => π)
                    (permutedParameter (B := BlockShape.uniform (k + 1) (n + 1) n.succ_pos)
                      Fin.revPerm fun j => ((a + k - j : ℝ) : ℂ)))
                  (inducedLie
                    (permutedBlocks (B := BlockShape.uniform (k + 1) (n + 1) n.succ_pos)
                      Fin.revPerm fun _ => π)
                    (permutedParameter (B := BlockShape.uniform (k + 1) (n + 1) n.succ_pos)
                      Fin.revPerm fun j => ((a + k - j : ℝ) : ℂ)))
                  A.1

/-- MW §I.11, before the Proposition, for `GL_{n+1}(ℝ)` and for `GL_{n+1}(ℂ)`. -/
def GenericSegmentImageStatement : Prop :=
  GenericSegmentImageFor ℝ realParameterSystem ∧
    GenericSegmentImageFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
