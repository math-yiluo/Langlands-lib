import Langlands.BaseChange.TwistedLeviInductionTransferProof
import Langlands.Representation.Induction.SmoothSplitStages

/-! # Induction in stages for the actual relative parabolics of block Levis -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear ConjugatePairRefinementRankProof Induction

universe u v z

section Matrices

variable {E : Type v} [Field E] {n : ℕ} {B C : BlockShape n}

/-- Refining a standard parabolic enlarges its unipotent radical. -/
theorem unipotentSubgroup_le_of_parabolic_le (hCB : C.parabolic E ≤ B.parabolic E) :
    B.unipotentSubgroup E ≤ C.unipotentSubgroup E := by
  intro g hg
  obtain ⟨hgB, hd⟩ := (B.mem_unipotentSubgroup_iff E g).mp hg
  have he (x y : Fin n) (hxy : B.coordinateBlock x = B.coordinateBlock y) :
      g x y = if x = y then 1 else 0 := by
    obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
    change B.coordinateBlock (B.index i a) = B.coordinateBlock (B.index j b) at hxy
    have hij : i = j := by simpa only [blk_index] using hxy
    subst j
    change g (B.index i a) (B.index i b) = if B.index i a = B.index i b then 1 else 0
    simp only [hd, (B.index i).injective.eq_iff]
  refine (C.mem_unipotentSubgroup_iff E g).mpr ⟨?_, ?_⟩
  · rw [mem_parabolic_iff_blk]
    intro x y hyx
    have hle := coordinateBlock_le_of_parabolic_le hCB hyx.le
    rcases hle.lt_or_eq with hlt | heq
    · exact (mem_parabolic_iff_blk B g).mp hgB x y hlt
    · have hne : x ≠ y := fun h => by simp [h] at hyx
      simp only [he x y heq.symm, ite_eq_right hne]
  · intro i a b
    have hC : C.coordinateBlock (C.index i a) = C.coordinateBlock (C.index i b) := by
      rw [blk_index, blk_index]
    have hB := le_antisymm (coordinateBlock_le_of_parabolic_le hCB hC.le)
      (coordinateBlock_le_of_parabolic_le hCB hC.ge)
    simp only [he _ _ hB, (C.index i).injective.eq_iff]

private theorem unipotentPart_mul_levi (g : B.parabolic E) :
    ((B.unipotentPart E g).val : GeneralLinear n E) *
      B.leviEmbedding E (B.leviProjection E g) = g.val := by
  change g.val * (B.leviEmbedding E (B.leviProjection E g))⁻¹ *
      B.leviEmbedding E (B.leviProjection E g) = g.val
  exact inv_mul_cancel_right _ _

/-- The finer parabolic is the preimage of the relative parabolic under the
coarser Levi projection. -/
theorem parabolic_mem_iff_projection_mem_relParabolic
    (hCB : C.parabolic E ≤ B.parabolic E) (g : B.parabolic E) :
    g.val ∈ C.parabolic E ↔ B.leviProjection E g ∈ relParabolic E B C := by
  let u := B.unipotentPart E g
  have huB : ((u.val : B.parabolic E) : GeneralLinear n E) ∈ B.unipotentSubgroup E :=
    ⟨u.val, u.2, rfl⟩
  have huC := ((C.mem_unipotentSubgroup_iff E _).mp
    (unipotentSubgroup_le_of_parabolic_le hCB huB)).1
  change g.val ∈ C.parabolic E ↔ B.leviEmbedding E (B.leviProjection E g) ∈ C.parabolic E
  rw [← unipotentPart_mul_levi g]
  exact (C.parabolic E).mul_mem_cancel_left huC

/-- The finer Levi projection is the composite with the relative projection. -/
theorem relProjection_leviProjection (hCB : C.parabolic E ≤ B.parabolic E)
    (g : C.parabolic E) :
    relProjection E B C
      ⟨B.leviProjection E (Subgroup.inclusion hCB g),
        (parabolic_mem_iff_projection_mem_relParabolic hCB (Subgroup.inclusion hCB g)).mp g.2⟩ =
      C.leviProjection E g := by
  let q := Subgroup.inclusion hCB g
  let u := B.unipotentPart E q
  obtain ⟨w, hw, hwu⟩ := unipotentSubgroup_le_of_parabolic_le hCB
    (show (u.val : GeneralLinear n E) ∈ B.unipotentSubgroup E from ⟨u.val, u.2, rfl⟩)
  let m : relParabolic E B C := ⟨B.leviProjection E q,
    (parabolic_mem_iff_projection_mem_relParabolic hCB q).mp g.2⟩
  have hm : relEmbedding E B C m = w⁻¹ * g := by
    apply Subtype.ext
    change B.leviEmbedding E (B.leviProjection E q) = (w.val)⁻¹ * g.val
    apply eq_inv_mul_iff_mul_eq.mpr
    change (w : GeneralLinear n E) = (u.val : GeneralLinear n E) at hwu
    rw [hwu]
    exact unipotentPart_mul_levi q
  change relProjection E B C m = _
  rw [relProjection_apply, hm, map_mul, map_inv,
    show C.leviProjection E w = 1 from hw, inv_one, one_mul]

end Matrices

section Stages

variable {E : Type v} [Field E] [TopologicalSpace E] [IsTopologicalRing E] {n : ℕ}
  {B C D : BlockShape n} {X : Type z} [AddCommGroup X] [Module ℂ X]

local notation "Ind[" B "," C "]" Ξ =>
  smoothInduced (relParabolic E B C) (MonoidHom.comp Ξ (relProjection E B C))

/-- Relative induction followed by ambient parabolic induction is the actual
ambient induction from the finer parabolic. -/
def ambientRelInductionStagesEquiv (hCB : C.parabolic E ≤ B.parabolic E)
    (Ξ : Representation ℂ (C.Levi E) X) :
    (smoothInduced (C.parabolic E) (Ξ.comp (C.leviProjection E))).Equiv
      (smoothInduced (B.parabolic E) ((Ind[B,C] Ξ).comp (B.leviProjection E))) := by
  let hQ := parabolic_mem_iff_projection_mem_relParabolic hCB
  let ρ := Ξ.comp (relProjection E B C)
  let e := smoothSplitStagesEquiv hCB (B.leviProjection E) hQ
    (B.leviProjectionContinuous E).continuous (B.leviInParabolic E)
    (B.leviInParabolicContinuous E).continuous (B.leviProjection_section E) ρ
  let eQ : Representation.Equiv (Ξ.comp (C.leviProjection E))
      (ρ.comp (splitStagesProjection hCB (B.leviProjection E) hQ)) :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ X) (fun g => by
      change Ξ (C.leviProjection E g) = Ξ (relProjection E B C
        (splitStagesProjection hCB (B.leviProjection E) hQ g))
      exact congrArg Ξ (relProjection_leviProjection hCB g).symm)
  exact (smoothInducedEquiv (C.parabolic E) eQ).trans e

omit [TopologicalSpace E] [IsTopologicalRing E] in
private theorem relParabolic_le (hDC : D.parabolic E ≤ C.parabolic E) :
    relParabolic E B D ≤ relParabolic E B C := fun _ hg => hDC hg

omit [TopologicalSpace E] [IsTopologicalRing E] in
private theorem relParabolic_mem_iff_projection_mem
    (hDC : D.parabolic E ≤ C.parabolic E) (g : relParabolic E B C) :
    g.val ∈ relParabolic E B D ↔ relProjection E B C g ∈ relParabolic E C D :=
  parabolic_mem_iff_projection_mem_relParabolic hDC (relEmbedding E B C g)

/-- Unnormalized smooth induction through two relative parabolics is evaluation
of the inner section at one. -/
def relInductionStagesEquiv (hCB : C.parabolic E ≤ B.parabolic E)
    (hDC : D.parabolic E ≤ C.parabolic E) (Ξ : Representation ℂ (D.Levi E) X) :
    (Ind[B,C] (Ind[C,D] Ξ)).Equiv (Ind[B,D] Ξ) := by
  let hQP := relParabolic_le (B := B) hDC
  let hQ := relParabolic_mem_iff_projection_mem (B := B) hDC
  let p := relProjection E B C
  let ρ := Ξ.comp (relProjection E C D)
  let e := smoothSplitStagesEquiv hQP p hQ (continuous_relProjection B C)
    (relLeviSection hCB) (continuous_relLeviSection hCB) (relProjection_section hCB) ρ
  let eQ : Representation.Equiv (ρ.comp (splitStagesProjection hQP p hQ))
      (Ξ.comp (relProjection E B D)) :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ X) (fun g => by
      change Ξ (relProjection E C D (splitStagesProjection hQP p hQ g)) =
        Ξ (relProjection E B D g)
      exact congrArg Ξ (relProjection_leviProjection hDC (relEmbedding E B D g)))
  exact e.symm.trans (smoothInducedEquiv (relParabolic E B D) eQ)

theorem relInductionStagesEquiv_eval (hCB : C.parabolic E ≤ B.parabolic E)
    (hDC : D.parabolic E ≤ C.parabolic E) (Ξ : Representation ℂ (D.Levi E) X)
    (f : SmoothFunctions (relParabolic E B C) ((Ind[C,D] Ξ).comp (relProjection E B C)))
    (g : B.Levi E) :
    eval _ _ (relInductionStagesEquiv hCB hDC Ξ f) g =
      eval (relParabolic E C D) _ (eval (relParabolic E B C) _ f g) 1 := by
  unfold relInductionStagesEquiv
  rw [Representation.Equiv.trans_apply, smoothInducedEquiv_eval]
  exact smoothSplitStagesEquiv_symm_eval (relParabolic_le hDC) (relProjection E B C)
    (relParabolic_mem_iff_projection_mem hDC) (continuous_relProjection B C)
    (relLeviSection hCB) (continuous_relLeviSection hCB) (relProjection_section hCB)
    (Ξ.comp (relProjection E C D)) f g

end Stages

section Twisting

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [Field E] [TopologicalSpace E] [IsTopologicalRing E]
  [Algebra F E] [IsModuleTopology F E] {n : ℕ}
  {B C D : BlockShape n} {X : Type z} [AddCommGroup X] [Module ℂ X]

set_option maxHeartbeats 1000000 in
/-- The relative induction-in-stages equivalence commutes with the actual
section twisting operators. -/
theorem relInductionStagesEquiv_twist (σ : E ≃ₐ[F] E)
    (hCB : C.parabolic E ≤ B.parabolic E) (hDC : D.parabolic E ≤ C.parabolic E)
    (Ξ : Representation ℂ (D.Levi E) X) (A : Ξ.Equiv (Ξ.comp (leviAut σ D).toMonoidHom))
    (f : SmoothFunctions (relParabolic E B C)
      ((smoothInduced (relParabolic E C D) (Ξ.comp (relProjection E C D))).comp
        (relProjection E B C))) :
    relInductionStagesEquiv hCB hDC Ξ
      (relInducedSigmaIntertwiner σ B C _ (relInducedSigmaIntertwiner σ C D Ξ A) f) =
      relInducedSigmaIntertwiner σ B D Ξ A (relInductionStagesEquiv hCB hDC Ξ f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change eval _ _ (relInductionStagesEquiv hCB hDC Ξ
      (relInducedSigmaIntertwiner σ B C _ (relInducedSigmaIntertwiner σ C D Ξ A) f)) g =
    eval _ _ (relInducedSigmaIntertwiner σ B D Ξ A (relInductionStagesEquiv hCB hDC Ξ f)) g
  rw [relInductionStagesEquiv_eval, eval_relInducedSigmaIntertwiner,
    eval_relInducedSigmaIntertwiner, eval_relInducedSigmaIntertwiner, map_one,
    relInductionStagesEquiv_eval]

end Twisting

end Langlands.BaseChange.TwistedLeviPaleyWiener
