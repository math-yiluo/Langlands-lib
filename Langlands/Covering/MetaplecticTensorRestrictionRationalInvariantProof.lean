import Langlands.Covering.CoveredBlockProductProof

/-! # Rational invariance of the metaplectic tensor restriction -/

universe u v

open Langlands.Global

namespace Langlands.Covering.GenuineAutomorphic

/-- The tensor restriction is left invariant under the lifted rational Levi. -/
theorem metaplecticTensorRestrictionRationalInvariant :
    MetaplecticTensorRestrictionRationalInvariantStatement.{u, v} := by
  intro K _ _ r E _ _ p B n s hs V hr hp hcomm hV G hG γ hγ x hx h
  obtain ⟨product_mul, product_surjective⟩ :=
    coveredBlockProduct_mul_surjective.{u, v} K r E p B n s hs hcomm
  obtain ⟨a, rfl⟩ := product_surjective hr hp h
  obtain ⟨γBlocks, rfl⟩ := hγ
  let y (i : Fin B.length) : coveredBlockRationalPowerSubgroup p B n s hs i :=
    ⟨coveredBlockRationalLift p B s hs i (γBlocks i),
      le_sup_left (a := (coveredBlockRationalLift p B s hs i).range) ⟨γBlocks i, rfl⟩⟩
  have hy : coveredBlockProduct p B n s hs y = x := by
    apply Subtype.ext
    apply Subtype.ext
    change (coveredLevi p B).subtype (coveredBlockProduct p B n s hs y).val =
      ((x : coveredLevi p B) : E)
    rw [coe_coveredBlockProduct, hx, map_list_prod, List.map_ofFn]
    let lift : B.Levi K →* E := s.comp (B.leviEmbedding K)
    let single (i : Fin B.length) : B.Levi K := Pi.mulSingle i (γBlocks i)
    change (List.ofFn ((lift : B.Levi K → E) ∘ single)).prod = lift γBlocks
    have hprod : (List.ofFn single).prod = γBlocks := by
      rw [List.ofFn_eq_map, ← Finset.noncommProd_toFinset (List.finRange B.length)
        single (fun i _ j _ _ => Pi.mulSingle_apply_commute γBlocks i j)
        (List.nodup_finRange _)]
      simpa only [List.toFinset_finRange, single] using Finset.noncommProd_mulSingle γBlocks
    simpa only [map_list_prod, List.map_ofFn] using congrArg lift hprod
  rw [← hy, ← product_mul]
  have hF := (mem_metaplecticTensorRestriction p B n s hs V G).mp hG
  change (G ∘ coveredBlockProduct p B n s hs) (y * a) = (G ∘ coveredBlockProduct p B n s hs) a
  refine Submodule.span_induction (p := fun F _ => F (y * a) = F a) ?_ ?_ ?_ ?_ hF
  · rintro F ⟨φs, hφs, rfl⟩
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨φ, hφ, hφeq⟩ := hφs i
    rw [← hφeq]
    exact hV i φ hφ (γBlocks i) (a i : coveredBlock p B i)
  · rfl
  · intro f g _ _ hf hg
    change f (y * a) + g (y * a) = f a + g a
    rw [hf, hg]
  · intro c f _ hf
    change c • f (y * a) = c • f a
    rw [hf]

end Langlands.Covering.GenuineAutomorphic
