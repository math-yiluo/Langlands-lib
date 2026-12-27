import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayTransport
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInversionDeterminant

/-! # The multiplicity-weighted sum on a restricted root ray -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Module

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R}

namespace Langlands.RealReductive.ParabolicPair

variable (S : ParabolicPair R)

def rayRoots (α : Dual ℝ S.splitPart) : Finset (Dual ℝ S.splitPart) :=
  (S.finite_rootSpace_ne_bot.subset
    (show {β | S.IsRoot β ∧ S.rootRay β = α} ⊆ _ from fun _ h => h.1.2)).toFinset

theorem mem_rayRoots {α β : Dual ℝ S.splitPart} :
    β ∈ S.rayRoots α ↔ S.IsRoot β ∧ S.rootRay β = α := Set.Finite.mem_toFinset _

/-- The sum of all roots with the given orientation and direction,
weighted by the real dimensions of their root spaces. -/
def raySum (α : Dual ℝ S.splitPart) : Dual ℝ S.splitPart :=
  ∑ β ∈ S.rayRoots α, (finrank ℝ (S.rootSpace β) : ℝ) • β

theorem raySum_apply (α : Dual ℝ S.splitPart) (X : S.splitPart) :
    S.raySum α X = ∑ β ∈ S.rayRoots α, (finrank ℝ (S.rootSpace β) : ℝ) * β X := by
  simp only [raySum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

variable {S}

theorem IsTraceDual.scale_form {β : Dual ℝ S.splitPart} {H : S.splitPart}
    (h : S.IsTraceDual β H) (c : ℝ) : S.IsTraceDual (c • β) (c • H) := by
  intro X
  rw [Submodule.coe_smul, traceForm_smul_left, h, LinearMap.smul_apply, smul_eq_mul]

/-- On a trace-dual line the value of the ray sum determines the axis. -/
theorem raySum_unique {α : Dual ℝ S.splitPart} {H H' : S.splitPart} {c d : ℝ}
    (h : S.IsTraceDual (c • α) H) (h' : S.IsTraceDual (d • α) H') (hc : c ≠ 0)
    (he : S.raySum α H = 2) (he' : S.raySum α H' = 2) : H = H' := by
  have hx := h.scale_form d
  rw [smul_comm] at hx
  have hy := hx.unique (h'.scale_form c)
  have hz := congrArg (S.raySum α) hy
  rw [map_smul, map_smul, he, he', smul_eq_mul, smul_eq_mul] at hz
  have hd : d = c := by linarith
  rw [hd] at hy
  exact (smul_right_injective _ hc) hy

end Langlands.RealReductive.ParabolicPair

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel
namespace WeylLift

open private rootSpace_transport from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanOppositeRepresentatives
open private ambientAdjoint from
  Langlands.Representation.RealReductive.LanglandsClassification.ParabolicConjugation

variable (a : WeylLift S P) (b : WeylLift S Q)

theorem rootMultiplicity (β : Dual ℝ P.splitPart) :
    finrank ℝ (P.rootSpace β) = finrank ℝ (S.rootSpace (a.split.symm.dualMap β)) :=
  ((ambientAdjoint R a.rep⁻¹).ofSubmodules _ _ (rootSpace_transport a β)).finrank_eq

theorem raySum_split {α : Dual ℝ P.splitPart} (ha : α ∈ P.rootDirections.roots) (X : P.splitPart) :
    P.raySum α X = S.raySum (P.mapDirection S a.split α) (a.split X) := by
  rw [P.raySum_apply, S.raySum_apply]
  apply Finset.sum_bij (fun β _ => a.split.symm.dualMap β)
  · intro β hβ
    obtain ⟨hr,rfl⟩ := P.mem_rayRoots.mp hβ
    exact S.mem_rayRoots.mpr ⟨a.isRoot_split hr, (ParabolicPair.mapDirection_rootRay a.split hr).symm⟩
  · exact fun _ _ _ _ h => a.split.symm.dualMap.injective h
  · intro γ hγ
    obtain ⟨hr,he⟩ := S.mem_rayRoots.mp hγ
    have hp : P.IsRoot (a.split.dualMap γ) := a.inverseLift.isRoot_split hr
    refine ⟨a.split.dualMap γ, P.mem_rayRoots.mpr ⟨hp,?_⟩, ?_⟩
    · obtain ⟨β,hβ,rfl⟩ := ha
      have hx := congrArg (S.mapDirection P a.split.symm) he
      rw [ParabolicPair.mapDirection_rootRay _ hr,
        ParabolicPair.mapDirection_inverse _ hβ (a.isRoot_split hβ)] at hx
      exact hx
    · ext Y
      rw [LinearEquiv.dualMap_apply, LinearEquiv.dualMap_apply, LinearEquiv.apply_symm_apply]
  · intro β _
    rw [a.rootMultiplicity, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]

/-- On a single crossing the inversion sum is the sum on one ray of the
common split dual, even if more than one root lies there. -/
theorem raySum_cross {α : Dual ℝ S.splitPart} (ha : α ∈ a.positiveDirections)
    (he : b.positiveDirections = RootArrangement.cross a.positiveDirections α) (X : S.splitPart) :
    S.raySum α X = P.rho (a.split.symm X) - Q.rho (b.split.symm X) := by
  have hn : α ∉ b.positiveDirections := by
    have hb : -α ∈ b.positiveDirections := by rw [he]; exact Set.mem_insert _ _
    exact (b.directions_chamber.neg_mem (a.directions_chamber.subset ha)).mp hb
  have hρ := (a.ratio b).inverseLift.rho_sub_eq_sum_inversions (a.split.symm X)
  have hs : (a.ratio b).inverseLift.split (a.split.symm X) = b.split.symm X := by
    change b.split.symm (a.split (a.split.symm X)) = _
    rw [LinearEquiv.apply_symm_apply]
  rw [hs] at hρ
  rw [hρ, S.raySum_apply]
  symm
  apply Finset.sum_bij (fun β _ => a.split.symm.dualMap β)
  · intro β hβ
    have hi : β ∈ (a.ratio b).inversions := Set.Finite.mem_toFinset _ |>.mp hβ
    have hr := a.isRoot_split hi.1.1
    have hp : S.rootRay (a.split.symm.dualMap β) ∈ a.positiveDirections := by
      rw [a.mem_positiveDirections hr, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
      exact hi.1.2
    have hm : S.rootRay (a.split.symm.dualMap β) ∉ b.positiveDirections :=
      fun h => hi.2.not_gt ((b.mem_positiveDirections hr).mp h)
    rw [he] at hm
    exact S.mem_rayRoots.mpr ⟨hr, Classical.byContradiction fun hh => hm (Or.inr ⟨hp,hh⟩)⟩
  · exact fun _ _ _ _ h => a.split.symm.dualMap.injective h
  · intro γ hγ
    obtain ⟨hr,rfl⟩ := S.mem_rayRoots.mp hγ
    have hp : P.IsRoot (a.split.dualMap γ) := a.inverseLift.isRoot_split hr
    refine ⟨a.split.dualMap γ, (Set.Finite.mem_toFinset _).mpr ?_, ?_⟩
    · refine ⟨⟨hp,(a.mem_positiveDirections hr).mp ha⟩,?_⟩
      change γ (a.split (a.split.symm (b.split Q.regularElement))) < 0
      rw [LinearEquiv.apply_symm_apply]
      exact (Q.isRoot_apply_regularElement_ne_zero (b.inverseLift.isRoot_split hr)).lt_or_gt.resolve_right
        (fun h => hn ((b.mem_positiveDirections hr).mpr h))
    · ext Y
      rw [LinearEquiv.dualMap_apply, LinearEquiv.dualMap_apply, LinearEquiv.apply_symm_apply]
  · intro β _
    rw [a.rootMultiplicity, LinearEquiv.dualMap_apply]

end WeylLift

namespace RootSpectrum
open WeylLift WeylLift.CompactLabel

variable (D : RootSpectrum S)

def NormalizedAxes : Prop := ∀ α ∈ S.rootDirections.roots, S.raySum α (D.axis α) = 2

variable {D}

theorem NormalizedAxes.transport (h : D.NormalizedAxes) (hd : D.TraceAxes)
    (a : WeylLift S S) {α : Dual ℝ S.splitPart} (ha : α ∈ S.rootDirections.roots) :
    D.axis (S.mapDirection S a.split α) = a.split (D.axis α) := by
  obtain ⟨β,hβ,rfl⟩ := ha
  have hr := a.isRoot_split hβ
  rw [ParabolicPair.mapDirection_rootRay _ hβ]
  have ht : S.rootRay (a.split.symm.dualMap β) ∈ S.rootDirections.roots := ⟨_,hr,rfl⟩
  have hs : S.rootRay β ∈ S.rootDirections.roots := ⟨_,hβ,rfl⟩
  obtain ⟨c,hc,hc'⟩ := hd _ ht
  obtain ⟨d,_,hd'⟩ := hd _ hs
  have hx := a.traceDual_split hd'
  let e := a.split.symm.dualMap β
  have he : a.split.symm.dualMap (d • S.rootRay β) =
      (d * |β S.regularElement|⁻¹ * |e S.regularElement|) • S.rootRay e := by
    simp only [ParabolicPair.rootRay, map_smul, smul_smul, mul_assoc]
    rw [mul_inv_cancel₀ (abs_ne_zero.mpr (S.isRoot_apply_regularElement_ne_zero hr)), mul_one]
  rw [he] at hx
  apply ParabolicPair.raySum_unique hc' hx hc (h _ ht)
  have hy := a.raySum_split hs (D.axis (S.rootRay β))
  rw [ParabolicPair.mapDirection_rootRay _ hβ, h _ hs] at hy
  exact hy.symm

theorem stable_of_normalized (h : D.NormalizedAxes) (hd : D.TraceAxes)
    (a : WeylLift S S) (hc : a.rep ∈ R.maximalCompact) {t : S.ComplexDual}
    (ht : a.parameter t = t) (hg : D.GradedTransport (S.mapDirection S a.split)) :
    D.StableAt (baseLabel S) ⟨S,a,hc⟩ t :=
  D.stable_of_self t a hc ht hg fun _ ha => h.transport hd a (((labeling S).chamber _).subset ha)

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
