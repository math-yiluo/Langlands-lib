import Langlands.Endoscopy.Rigid.LevelTransition

/-! # Compactness of `u(K)` and the projections to finite levels -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

/-- The compatible families form a closed subset of the product of the finite levels. -/
theorem isClosed_uSubgroup :
    IsClosed (uSubgroup F K : Set (∀ i : Level F K, LevelU i)) := by
  have : (uSubgroup F K : Set (∀ i : Level F K, LevelU i)) =
      ⋂ (i : Level F K) (j : Level F K) (h : i ≤ j), {x | transitionU h (x j) = x i} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
    isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply j)) (continuous_apply i)

/-- `u(K)` is compact. -/
instance compactSpace_U : CompactSpace (U F K) :=
  isCompact_iff_compactSpace.mp isClosed_uSubgroup.isCompact

theorem continuous_levelProj (i : Level F K) : Continuous (levelProj i : U F K → LevelU i) :=
  (continuous_apply i).comp continuous_subtype_val

/-- The projection `u(K) → u_{E/F,n}(K)` is Galois equivariant. -/
theorem levelProj_smul (i : Level F K) (σ : K ≃ₐ[F] K) (x : U F K) :
    levelProj i (σ • x) = σ • levelProj i x := rfl

end Langlands.Endoscopy.Rigid
