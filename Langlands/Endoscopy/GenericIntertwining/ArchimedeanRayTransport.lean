import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberScalar

/-! # Transport of chamber products along the split equivalence of a lift -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P T Q : ParabolicPair R}

namespace Langlands.RealReductive.ParabolicPair

theorem rootRay_pos_smul (S : ParabolicPair R) {c : ℝ} (hc : 0 < c)
    (α : Module.Dual ℝ S.splitPart) : S.rootRay (c • α) = S.rootRay α := by
  rw [rootRay, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc,
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one, rootRay]

/-- Push a covector along a split equivalence and normalize on the new regular element. -/
def mapDirection (S T : ParabolicPair R) (e : S.splitPart ≃ₗ[ℝ] T.splitPart)
    (α : Module.Dual ℝ S.splitPart) : Module.Dual ℝ T.splitPart :=
  T.rootRay (e.symm.dualMap α)

theorem mapDirection_rootRay (e : S.splitPart ≃ₗ[ℝ] T.splitPart)
    {α : Module.Dual ℝ S.splitPart} (h : S.IsRoot α) :
    S.mapDirection T e (S.rootRay α) = T.rootRay (e.symm.dualMap α) := by
  change T.rootRay (e.symm.dualMap (|α S.regularElement|⁻¹ • α)) = _
  rw [map_smul, T.rootRay_pos_smul (S.rootRay_factor_pos h)]

theorem mapDirection_inverse (e : S.splitPart ≃ₗ[ℝ] T.splitPart)
    {α : Module.Dual ℝ S.splitPart} (h : S.IsRoot α) (h' : T.IsRoot (e.symm.dualMap α)) :
    T.mapDirection S e.symm (S.mapDirection T e (S.rootRay α)) = S.rootRay α := by
  rw [mapDirection_rootRay e h, mapDirection_rootRay e.symm h']
  congr 1
  ext X
  rw [LinearEquiv.dualMap_apply, LinearEquiv.dualMap_apply, LinearEquiv.symm_symm,
    LinearEquiv.symm_apply_apply]

end Langlands.RealReductive.ParabolicPair

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel
namespace WeylLift

open ParabolicPair

/-- A change of split spaces preserving the indicated positive roots induces a
bijection on their reduced directions, even for nonreduced root systems. -/
theorem bijOn_mapDirection (a : WeylLift S P) (b : WeylLift T Q)
    (e : S.splitPart ≃ₗ[ℝ] T.splitPart)
    (he : ∀ α, (S.IsRoot α ∧ 0 < α (a.split P.regularElement)) ↔
      T.IsRoot (e.symm.dualMap α) ∧ 0 < e.symm.dualMap α (b.split Q.regularElement)) :
    Set.BijOn (S.mapDirection T e) a.positiveDirections b.positiveDirections := by
  have hl (α) (h : α ∈ a.positiveDirections) :
      S.mapDirection T e α ∈ b.positiveDirections ∧
      T.mapDirection S e.symm (S.mapDirection T e α) = α := by
    obtain ⟨β, hβ, rfl⟩ := h.1
    obtain ⟨hr,hp⟩ := (he β).mp ⟨hβ,(a.mem_positiveDirections hβ).mp h⟩
    refine ⟨?_,mapDirection_inverse e hβ hr⟩
    rw [mapDirection_rootRay e hβ, b.mem_positiveDirections hr]
    exact hp
  refine ⟨fun α h => (hl α h).1, ?_, ?_⟩
  · intro α hα β hβ hh
    rw [← (hl α hα).2, ← (hl β hβ).2, hh]
  · intro β hβ
    obtain ⟨γ,hγ,rfl⟩ := hβ.1
    have hid : e.symm.dualMap (e.dualMap γ) = γ := by
      ext X
      rw [LinearEquiv.dualMap_apply, LinearEquiv.dualMap_apply, LinearEquiv.apply_symm_apply]
    have ht := (he (e.dualMap γ)).mpr (by rw [hid]; exact ⟨hγ,(b.mem_positiveDirections hγ).mp hβ⟩)
    refine ⟨S.rootRay (e.dualMap γ), (a.mem_positiveDirections ht.1).mpr ht.2, ?_⟩
    rw [mapDirection_rootRay e ht.1, hid]

/-- A Weyl lift alone gives the direction bijection between the positive
system at its target and the target chamber expressed on the source dual. -/
theorem pullRay_bijOn (a : WeylLift S P) :
    Set.BijOn (P.mapDirection S a.split) (unitLift P).positiveDirections a.positiveDirections := by
  apply bijOn_mapDirection
  intro β
  change (P.IsRoot β ∧ 0 < β P.regularElement) ↔ S.IsRoot (a.split.symm.dualMap β) ∧ _
  rw [LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
  refine and_congr_left fun _ => ⟨a.isRoot_split, fun h => ?_⟩
  have hh : P.IsRoot (a.split.dualMap (a.split.symm.dualMap β)) := a.inverseLift.isRoot_split h
  have he : a.split.dualMap (a.split.symm.dualMap β) = β := by
    ext X
    rw [LinearEquiv.dualMap_apply, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
  rwa [he] at hh

end WeylLift

namespace RootSpectrum
open WeylLift WeylLift.CompactLabel

variable (D : RootSpectrum S) (j : CompactLabel S) (t : S.ComplexDual)

/-- Stability of the graded L-data ignores the order of the grades and the
choices entering only the epsilon factors. -/
def GradedTransport (e : Module.Dual ℝ S.splitPart → Module.Dual ℝ S.splitPart) : Prop :=
  ∀ α ∈ (labeling S).pos (baseLabel S),
    ((D.blocks (e α)).terms.map fun x => (x.1, x.2.grade.L)).Perm
      ((D.blocks α).terms.map fun x => (x.1, x.2.grade.L))

theorem stable_of_graded {e : Module.Dual ℝ S.splitPart → Module.Dual ℝ S.splitPart}
    (hb : Set.BijOn e ((labeling S).pos (baseLabel S)) ((labeling S).pos j))
    (hg : D.GradedTransport e)
    (ha : ∀ α ∈ (labeling S).pos (baseLabel S), t (D.axis (e α)) = t (D.axis α)) :
    D.StableAt (baseLabel S) j t := by
  refine ⟨e,hb,?_⟩
  intro α hα
  rw [ha α hα]
  have hp := ((hg α hα).map (fun x => x.2.L.denominator (1 + (x.1.val : ℂ) * t (D.axis α)))).prod_eq
  simpa only [ArchimedeanFactors.WallSpectrum.plus, List.map_map, Function.comp_def] using hp

/-- The positive-root identification can be the one induced by a twist. -/
theorem stable_of_twist (θ : S.splitPart ≃ₗ[ℝ] j.pair.splitPart)
    (he : ∀ α, (S.IsRoot α ∧ 0 < α S.regularElement) ↔
      j.pair.IsRoot (θ.symm.dualMap α) ∧ 0 < θ.symm.dualMap α j.pair.regularElement)
    (ht : ∀ X, j.lift.parameter t (θ X) = t X)
    (hg : D.GradedTransport (j.pair.mapDirection S j.lift.split ∘ S.mapDirection j.pair θ))
    (ha : ∀ α ∈ (labeling S).pos (baseLabel S),
      D.axisAt j (j.pair.mapDirection S j.lift.split (S.mapDirection j.pair θ α)) = θ (D.axis α)) :
    D.StableAt (baseLabel S) j t := by
  have hb := (pullRay_bijOn j.lift).comp
    (bijOn_mapDirection (unitLift S) (unitLift j.pair) θ he)
  refine D.stable_of_graded j t hb hg fun α hα => ?_
  rw [← ht (D.axis α), ← ha α hα]
  change t _ = t (j.lift.split (j.lift.split.symm _))
  rw [LinearEquiv.apply_symm_apply, Function.comp_apply]

/-- At an ordinary self-lift, only the graded data, axis transport and
stabilization of the spectral parameter have to be checked. -/
theorem stable_of_self (a : WeylLift S S) (hc : a.rep ∈ R.maximalCompact)
    (ht : a.parameter t = t) (hg : D.GradedTransport (S.mapDirection S a.split))
    (ha : ∀ α ∈ (labeling S).pos (baseLabel S),
      D.axis (S.mapDirection S a.split α) = a.split (D.axis α)) :
    D.StableAt (baseLabel S) ⟨S,a,hc⟩ t := by
  refine D.stable_of_graded _ t (pullRay_bijOn a) hg fun α hα => ?_
  rw [ha α hα]
  exact DFunLike.congr_fun ht (D.axis α)

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
