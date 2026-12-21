import Langlands.Endoscopy.Tempered.OrderedTests

/-! # Transfer of a residual match to the connected endoscopic product -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open HarmonicAnalysis

universe u v w i g r o a t e

/-- Combine the matched tensor sums on the full product and transport their
restriction to the connected product. The same test realizes every functional
identity and the prescribed normalized packet value. -/
theorem residualFactorTransfer : ResidualFactorTransferStatement.{u,v,w,i,g,r,o,a,t,e} := by
  intro W _ _ K B D allowed x s ε E L R S Z _ _ δ Γ F G hmatch f z hz
  obtain ⟨n, c, φ, m, y, hy, hcoset, hval⟩ := hz
  let p (b : E.Tests) : SchwartzBruhat (L.X × R.X) :=
    SchwartzBruhat.tensor b.1.val b.2.val
  let q (k : Fin n) := ∑ j, p (y k j)
  let T := ∑ k, c k • q k
  -- Each matching relation concerns the entire inner sum of functions.
  have hq (k : Fin n) (γ : Γ) : F γ (φ k) = G γ (q k) := by
    refine hmatch (φ k) (hy k).2.1 (q k) ?_ γ
    unfold q
    rw [Submodule.coe_sum]
    exact (hy k).2.2
  have hp (b : E.Tests) (a : L.X × R.X) (ha : a ∉ connectedPair L R) : p b a = 0 := by
    change b.1.val.val a.1 * b.2.val.val a.2 = 0
    by_cases h : a.1 ∈ L.identity
    · rw [b.2.property a.2 (fun h' => ha ⟨h, h'⟩), mul_zero]
    · rw [b.1.property a.1 h, zero_mul]
  have hT (a : L.X × R.X) (ha : a ∉ connectedPair L R) : T a = 0 := by
    simp only [T, q, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, hp _ a ha, Finset.sum_const_zero, smul_zero]
  have hS (b : E.Tests) : S (p b) = E.value b := by
    unfold S p
    rw [Distribution.tensor_apply_tensor, packetAtZero_apply, packetAtZero_apply]
    rfl
  refine ⟨pairRestriction L R δ T, ?_⟩
  rw [pairExtension_restriction L R δ T hT]
  constructor
  · intro γ
    rw [hcoset]
    simp only [T, map_sum, map_smul, hq]
  · simpa only [T, q, map_sum, map_smul, smul_eq_mul, hS] using hval

end Langlands.Endoscopy.Tempered
