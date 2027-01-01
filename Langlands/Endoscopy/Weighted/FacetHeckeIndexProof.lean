import Langlands.Endoscopy.Weighted.FacetHeckeIndexReductionProof
import Langlands.Endoscopy.Weighted.FacetIwahoriBruhatProof
import Langlands.Endoscopy.Weighted.FacetHeckeDescent

/-! # Common Hecke indices with prescribed central height -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

/-- The two-alcove Bruhat decompositions of the translation and its compact
factor give common Hecke indices for all grades with the prescribed height. -/
theorem heckeIndex : HeckeIndexStatement.{i,x,y,r,u,w} := by
  intro D I R S T q k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ v v' N
    hN hD he h₀ hv hv' Y Z U J b τ m hm hb
  obtain ⟨c₀, hc⟩ := J.exists_adapted h₀
  obtain ⟨p₁, hp₁⟩ := Y.realizes.exists_lowerAlcove h₀ hv
  obtain ⟨p', hp'⟩ := Y.realizes.exists_lowerAlcove h₀ hv'
  obtain ⟨n, h, x, hn, hx, hroot, hheight⟩ :=
    U.exists_index_lift_of_decomposition he h₀ hv hv' hp₁.1 hp₁.2.1 hp'.1 hp'.2.1 hm.bounds hb
      (Inherited.twoAlcoveBruhat hN hD he h₀ hp'.1 hp₁.1 Y m).exists
  obtain ⟨p₂, hp₂⟩ := Y.realizes.exists_twistedAlcove h₀ hv hc n
  obtain ⟨n', hn', hmaps⟩ :=
    U.exists_residual_indices_of_decomposition h₀ hv hp₂.1 hp₂.2.1 hp₁.1 hp₁.2.1 hn x hx hm
      (Inherited.twoAlcoveBruhat hN hD he h₀ hp₂.1 hp₁.1 Y x.val).exists
  obtain ⟨n₁, hn₁⟩ :=
    Y.exists_alcove_index iwahoriWeylLift alcoveStep hN hD he h₀ hc.1 hc.2.1 hp₁.1
  obtain ⟨n₂, hn₂⟩ :=
    Y.exists_alcove_index iwahoriWeylLift alcoveStep hN hD he h₀ hc.1 hc.2.1 hp₂.1
  obtain ⟨n₄, n₅, ht, heq, hf⟩ := Y.realizes.translation_mul_spherical h₀ (n * n₂)
  exact ⟨c₀, n, n', n₁, n₂, n₅, (n * n₂).val v₀ - v₀, hc,
    ⟨hroot, hn', ⟨n₄, ht, heq, hf⟩, p₁, p₂, hp₁, hn₁, hp₂, hn₂, hmaps⟩, hheight⟩

end Langlands.Endoscopy.Weighted.Facet
