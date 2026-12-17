import Langlands.Endoscopy.ConnectedCentreBoundary
import Langlands.Ngo.Local.InertiaWeylCriterionProof

/-! # The inertia obstruction on a cocharacter lattice -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard ConnectedCentreDatum Multiplicative

universe u v w z

variable (D : BasedDatum.{u,v,v}) (s : D.datum.weylGroup)

/-- Difference in the original lattice obtained by acting contravariantly by
`s` on an auxiliary cocharacter. For `s` the Weyl part of inertia `σ`, the
coweight map here acts as `σ⁻¹`. -/
def lieWeylDifference : Y D →ₗ[ℤ] D.Y :=
  (retractCochar D).comp ((weylEquiv D s).val.coweightMap - LinearMap.id)

theorem embed_lieWeylDifference (b : Y D) :
    embed D (lieWeylDifference D s b) = (weylEquiv D s).val.coweightMap b - b :=
  embed_retract_difference D s b

variable {L : Type z} [Field L] (κ : Multiplicative D.Y →* Lˣ)

/-- The obstruction vanishes exactly on the Weyl group of the endoscopic roots,
including when the original datum has disconnected centre. -/
theorem lieWeylDifference_trivial_iff :
    (∀ b : Y D, κ (ofAdd (lieWeylDifference D s b)) = 1) ↔ s ∈ dualRootWeyl D κ := by
  let η : Multiplicative (auxiliary D).Y →* Lˣ :=
    κ.comp (retractCochar D).toAddMonoidHom.toMultiplicative
  have hm := Ngo.Local.map_dualRootWeyl D (auxiliary D) (Equiv.refl D.I) (weylEquiv D)
    (weylEquiv_ofIdx D) κ η (by
      intro i
      change κ _ = κ (ofAdd (retractCochar D (embed D (D.datum.coroot i))))
      rw [retractCochar_embed])
  have hw : s ∈ dualRootWeyl D κ ↔ weylEquiv D s ∈ dualRootWeyl (auxiliary D) η := by
    rw [← hm]
    constructor
    · exact fun h => ⟨s, h, rfl⟩
    · rintro ⟨t, ht, he⟩
      exact (weylEquiv D).injective he ▸ ht
  refine Iff.trans ?_ ((dualWeylStabilizer (auxiliary D) η (weylEquiv D s)).trans hw.symm)
  apply forall_congr'
  intro b
  change κ (ofAdd (retractCochar D ((weylEquiv D s).val.coweightMap b - b))) = 1 ↔
    κ (ofAdd (retractCochar D ((weylEquiv D s).val.coweightMap b))) =
      κ (ofAdd (retractCochar D b))
  rw [map_sub, ofAdd_sub, map_div, div_eq_one]

theorem exists_lieWeylDifference (hs : s ∉ dualRootWeyl D κ) :
    ∃ b : Y D, κ (ofAdd (lieWeylDifference D s b)) ≠ 1 :=
  not_forall.mp (mt (lieWeylDifference_trivial_iff D s κ).mp hs)

/-- The sum over the full splitting group vanishes. Only the action at the
selected inertia element is required to be purely Weyl. -/
theorem lieWeylDifference_trace {G : Type w} [Group G] [Fintype G]
    (ρ : Representation ℤ G D.Y) (τ : Representation ℤ G (Y D))
    (he : ∀ g y, embed D (ρ g y) = τ g (embed D y)) (σ : G)
    (hσ : ∀ b, τ σ⁻¹ b = (weylEquiv D s).val.coweightMap b) (b : Y D) :
    ∑ g : G, ρ g (lieWeylDifference D s b) = 0 := by
  apply embed_injective D
  rw [map_sum, map_zero]
  simp_rw [he, embed_lieWeylDifference, ← hσ, map_sub, ← Module.End.mul_apply, ← map_mul]
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.mulRight σ⁻¹) (fun g => τ g b)

end Langlands.Endoscopy.Weighted
