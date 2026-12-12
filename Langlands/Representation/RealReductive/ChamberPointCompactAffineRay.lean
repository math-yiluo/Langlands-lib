import Langlands.Representation.RealReductive.ChamberPointRayNormalization
import Langlands.Representation.RealReductive.FaceRayZeroLeviExpansion
import Batteries.Tactic.OpenPrivate

/-! # Uniform entrance of affine face rays into the minimal chamber -/

noncomputable section

set_option autoImplicit false

open Filter Module Set

namespace Langlands.RealReductive.ParabolicPair

open private zeroLeviSplitProjection_of_mem from Langlands.Representation.RealReductive.ZeroLeviMinimalPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)

local instance compactAffineNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance compactAffineNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸

/-- After a strictly positive complementary shift, affine rays in an
open face direction enter the open minimal chamber uniformly for compact
sets of the complementary base point and the positive shift. -/
def ChamberPointCompactAffineRayStatement : Prop :=
  ∀ (hmin : P₀.IsMinimal) {H₀ : P₀.splitPart} (hH₀ : H₀ ∈ P₀.closedPositiveChamber),
    let P := P₀.chamberPointParabolic hmin H₀
    let h := P₀.chamberPointStandardFace hmin hH₀
    let Q := P₀.zeroLeviMinimalPair P hmin h.splitPart_le
    let L := CoefficientExpansion.zeroLeviSplitInclusion hmin h
    ∀ H ∈ P.openPositiveChamber, ∀ X ∈ Q.openPositiveChamber,
      ∀ (K : Set Q.closedPositiveChamber), IsCompact K →
        ∀ l u : ℝ, 0 < l →
          ∀ᶠ t : ℝ in atTop, ∀ T ∈ K, ∀ s ∈ Icc l u,
            h.inclusion (t • H) + L (T.val + s • X) ∈ P₀.openPositiveChamber

set_option maxHeartbeats 650000 in
theorem chamberPointCompactAffineRay : ChamberPointCompactAffineRayStatement P₀ := by
  intro hmin H₀ hH₀ P h Q L H hH X hX K hK l u hl
  change ∀ᶠ t : ℝ in atTop, ∀ T ∈ K, ∀ s ∈ Icc l u, ∀ α ∈ P₀.positiveRoots,
    0 < α (h.inclusion (t • H) + L (T.val + s • X))
  have hr (U : Q.splitPart) : P₀.zeroLeviSplitProjection P hmin h.splitPart_le (L U) = U :=
    zeroLeviSplitProjection_of_mem P₀ P hmin h.splitPart_le U
  have hall : ∀ᶠ t : ℝ in atTop, ∀ α ∈ P₀.positiveRoots, ∀ T ∈ K, ∀ s ∈ Icc l u,
      0 < α (h.inclusion (t • H) + L (T.val + s • X)) := by
    apply P₀.positiveRoots_finite.eventually_all.mpr
    intro α hα
    rcases P₀.restrict_positiveRoot_chamberPoint hmin hH₀ hα with ⟨hzero, hvan⟩ | ⟨_, hpos⟩
    · refine Eventually.of_forall fun t T _ s hs => ?_
      have hvan' : α (h.inclusion (t • H)) = 0 := LinearMap.congr_fun hvan (t • H)
      obtain ⟨β, hβ, he⟩ := (zeroLeviMinimalPositiveRoots P₀ P hmin h.splitPart_le α).mp
        ⟨hα, hzero⟩
      have hb (U : Q.splitPart) : α (L U) = β U := by
        rw [← he, LinearMap.comp_apply, hr]
      rw [map_add, hvan', zero_add, hb, map_add, map_smul, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (T.property β hβ) (mul_pos (hl.trans_le hs.1) (hX β hβ))
    · have hdir : 0 < α (h.inclusion H) := hH _ hpos
      let a (q : Q.closedPositiveChamber × ℝ) := α (L (q.1.val + q.2 • X))
      have ha : Continuous a :=
        α.continuous_of_finiteDimensional.comp (L.continuous_of_finiteDimensional.comp
          ((continuous_subtype_val.comp continuous_fst).add (continuous_snd.smul continuous_const)))
      obtain ⟨b, hb⟩ := ((hK.prod isCompact_Icc).image ha).bddBelow
      filter_upwards [eventually_gt_atTop (-b / α (h.inclusion H))] with t ht T hT s hs
      have hba : b ≤ a (T, s) := hb ⟨(T, s), ⟨hT, hs⟩, rfl⟩
      have ht' := (div_lt_iff₀ hdir).mp ht
      rw [map_add, map_smul h.inclusion, map_smul, smul_eq_mul]
      change 0 < t * α (h.inclusion H) + a (T, s)
      linarith
  exact hall.mono fun _ ht T hT s hs α hα => ht α hα T hT s hs

end Langlands.RealReductive.ParabolicPair
