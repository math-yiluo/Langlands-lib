import Langlands.Endoscopy.Cover.PinnedDualGroupChange

/-! # The action of a pinned Weil section on matrix points -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Endoscopy.Cover.PinnedDualGroup

open LocalDuality TransferFactor Parameter Generic

universe u v w

/-- A pinned automorphism preserves the normalized simple root parameters.
On the embedded dual torus it acts by the prescribed contragredient action
followed by the inverse Weyl correction. -/
theorem weilSection : WeilSectionStatement.{u, v, w} := by
  intro F K _ _ _ T I P b W _ _ q L D s hs
  constructor
  · intro w i hi
    obtain ⟨θ, hθ, _⟩ := hs.pinned w
    let a : D.pinning.base.support := ⟨_, D.mem_pinning_base hi⟩
    let a' := θ.simpleIndex a
    have hi' := (D.mem_base_iff a').mp a'.property
    refine ⟨_, hi', fun c => ?_⟩
    have he : (⟨_, D.mem_pinning_base hi'⟩ : D.pinning.base.support) = a' :=
      Subtype.ext (Equiv.symm_apply_apply D.datum.indexEquiv a')
    rw [D.rootEmbedding_of_mem hi, D.rootEmbedding_of_mem hi', he]
    simp only [MonoidHom.comp_apply, simpleRootPoint, MonoidHom.mk'_apply]
    rw [← hθ, θ.map_rationalPoint]
  · intro w
    obtain ⟨θ, hθ, ω, hω⟩ := hs.pinned w
    refine ⟨ω, fun t => ?_⟩
    let t' := weylOnDual P ω⁻¹ (Cover.dualAct (torusAction F K T) (q w) t)
    have he : rationalPoints.map (CommGroupScheme.groupHom θ.torusIso.hom) (D.torusPoint t) =
        D.torusPoint t' := by
      apply D.pinning.isSplitTorus.eq_of_characterValues_eq
      intro χ
      rw [characterValues_map_groupHom, D.characterValues_torusPoint, D.characterValues_torusPoint,
        ← characterLattice.congr_symm_apply θ.torusIso χ, hω χ]
      rfl
    change s w * D.matrix (rationalPoints.map D.pinning.inclusion (D.torusPoint t)) * (s w)⁻¹ =
      D.matrix (rationalPoints.map D.pinning.inclusion (D.torusPoint t'))
    rw [← hθ, θ.map_inclusion, he]

end Langlands.Endoscopy.Cover.PinnedDualGroup
