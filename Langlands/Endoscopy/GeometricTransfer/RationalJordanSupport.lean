import Langlands.Endoscopy.GeometricTransfer.SemisimpleSupport
import Langlands.TraceFormula.GeometricKernel.JordanProof
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionSemisimple
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction

/-! # Rational semisimple parts and geometric support -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.GeometricTransfer

open SimultaneousTransfer Langlands.GroupScheme TraceFormula.GeometricKernel
open scoped SimultaneousTransfer.PointInstances

universe u v

variable {F : Type u} [Field F] {G J : GroupScheme (Spec (CommRingCat.of F))}

theorem isSemisimplePart_iff {α : G ≅ G} {x s : rationalPoints G} :
    IsSemisimplePart α x s ↔ TwistedSemisimple α s ∧
      ∃ u ∈ (rationalTwist α).centralizer s, unipotentPoint u ∧
        (rationalTwist α).left u s = x := by
  constructor
  · rintro ⟨hs, u, hu, h₁, h₂⟩
    refine ⟨hs, u, ?_, hu, h₁.symm⟩
    change u⁻¹ * s * rationalPoints.mapEquiv α u = s
    rw [mul_assoc, ← h₂, h₁, inv_mul_cancel_left]
  · rintro ⟨hs, u, hc, hu, rfl⟩
    refine ⟨hs, u, hu, rfl, ?_⟩
    change u⁻¹ * s * rationalPoints.mapEquiv α u = s at hc
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hc
    exact hc.symm

variable [CharZero F] (hG : IsConnectedReductive G) (α : G ≅ G)

/-- The rational semisimple part in the twisted space in left coordinates. -/
def jordanBase (x : rationalPoints G) : rationalPoints G :=
  (existsUnique_semisimplePart F G hG α x).choose

theorem jordanBase_spec (x : rationalPoints G) :
    IsSemisimplePart α x (jordanBase hG α x) :=
  (existsUnique_semisimplePart F G hG α x).choose_spec.1

theorem jordanBase_eq_iff {x s : rationalPoints G} :
    jordanBase hG α x = s ↔ IsSemisimplePart α x s :=
  ⟨fun e => e ▸ jordanBase_spec hG α x,
    fun h => (existsUnique_semisimplePart F G hG α x).unique (jordanBase_spec hG α x) h⟩

theorem jordanBase_fixed_iff {s : rationalPoints G} :
    jordanBase hG α s = s ↔ TwistedSemisimple α s :=
  (jordanBase_eq_iff hG α).trans ⟨fun h => h.1, IsSemisimplePart.self⟩

theorem jordanBase_idem (x : rationalPoints G) :
    jordanBase hG α (jordanBase hG α x) = jordanBase hG α x :=
  (jordanBase_fixed_iff hG α).mpr (jordanBase_spec hG α x).1

theorem jordanBase_conj (g x : rationalPoints G) :
    jordanBase hG α ((rationalTwist α).conj g x) =
      (rationalTwist α).conj g (jordanBase hG α x) :=
  (jordanBase_eq_iff hG α).mpr ((jordanBase_spec hG α x).conj g)

theorem overSemisimple_eq_preimage (O : Set (rationalPoints G)) :
    overSemisimple α O = jordanBase hG α ⁻¹' O := by
  ext x
  constructor
  · rintro ⟨s, hO, h⟩
    rwa [mem_preimage, (jordanBase_eq_iff hG α).mpr (isSemisimplePart_iff.mpr h)]
  · intro hx
    exact ⟨_, hx, isSemisimplePart_iff.mp (jordanBase_spec hG α x)⟩

include hG in
theorem overSemisimple_disjoint {O N : Set (rationalPoints G)} (h : Disjoint O N) :
    Disjoint (overSemisimple α O) (overSemisimple α N) := by
  rw [overSemisimple_eq_preimage hG, overSemisimple_eq_preimage hG]
  exact h.preimage _

theorem jordanParameter_iff {T : Type v} (p : rationalPoints G → T) :
    JordanParameter α p ↔ ∀ x, p x = p (jordanBase hG α x) := by
  constructor
  · intro hp x
    obtain ⟨hs, u, hc, hu, he⟩ := isSemisimplePart_iff.mp (jordanBase_spec hG α x)
    exact (congrArg p he.symm).trans (hp.constant _ hs u hc hu)
  · intro hp
    constructor
    · intro x
      rw [overSemisimple_eq_preimage hG]
      exact mem_univ _
    · intro s hs u hc hu
      apply (hp _).trans
      exact congrArg p ((jordanBase_eq_iff hG α).mpr
        (isSemisimplePart_iff.mpr ⟨hs, u, hc, hu, rfl⟩))

theorem jordanParameter_comp {T : Type v} (p : rationalPoints G → T) :
    JordanParameter α (p ∘ jordanBase hG α) :=
  (jordanParameter_iff hG α _).mpr fun x => congrArg p (jordanBase_idem hG α x).symm

variable {α} {φ : J ≅ J} (E : Auxiliary α φ)

theorem jordanBase_project (x : rationalPoints J) :
    jordanBase E.downstairs.isConnectedReductive α (E.project x) =
      E.project (jordanBase E.upstairs.isConnectedReductive φ x) := by
  let s := jordanBase E.upstairs.isConnectedReductive φ x
  obtain ⟨hs, u, hc, hu, he⟩ := isSemisimplePart_iff.mp
    (jordanBase_spec E.upstairs.isConnectedReductive φ x)
  refine (jordanBase_eq_iff _ _).mpr (isSemisimplePart_iff.mpr
    ⟨twistedSemisimple_project E s hs, E.project u, ?_, IsUnipotentSection.map_of_hom E.π hu, ?_⟩)
  · change (rationalTwist α).conj (E.project u) (E.project s) = E.project s
    rw [← E.project_conj]
    exact congrArg E.project hc
  · exact (map_mul E.project u s).symm.trans (congrArg E.project he)

include E in
theorem overSemisimple_project (O : Set (rationalPoints G)) :
    E.project ⁻¹' overSemisimple α O = overSemisimple φ (E.project ⁻¹' O) := by
  rw [overSemisimple_eq_preimage E.downstairs.isConnectedReductive,
    overSemisimple_eq_preimage E.upstairs.isConnectedReductive]
  ext x
  simp only [mem_preimage, jordanBase_project]

theorem JordanParameter.project {T : Type v} {p : rationalPoints G → T}
    (hp : JordanParameter α p) : JordanParameter φ (p ∘ E.project) := by
  apply (jordanParameter_iff E.upstairs.isConnectedReductive φ _).mpr
  intro x
  simp only [Function.comp_apply, ← jordanBase_project]
  exact (jordanParameter_iff E.downstairs.isConnectedReductive α p).mp hp _

end Langlands.Endoscopy.GeometricTransfer
