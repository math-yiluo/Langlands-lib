import Langlands.Stabilization.Spectral.FixedRadius
import Langlands.Shimura.LevelHeckeBasis

/-! # Absolute convergence on a fiber of the radius -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

theorem awayHeckeValue_injective {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (D : Subgroup G) (K : CompactOpenLevel D) :
    Function.Injective (awayHeckeValue D K) := by
  intro χ ψ h
  apply AlgHom.ext
  intro a
  have ha : a ∈ Submodule.span ℂ (Set.range fun g : D =>
      (doubleCoset K g : LevelHeckeAlgebra ℂ K.subgroup)) := by
    rw [span_doubleCoset]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g, rfl⟩ := ha
    simpa only [awayHeckeValue, dite_eq_left g.property] using congrFun h g.val
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c _ _ ha => rw [map_smul, map_smul, ha]

theorem heckeLabel_injective {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (V : Finset (Langlands.Global.FinitePlace F)) (K : CompactOpenLevel (awayPoints F G V)) :
    Function.Injective (heckeLabel hsmooth V K) := by
  intro a b h
  exact Prod.ext (congrArg Label.ν h)
    (awayHeckeValue_injective (awayPoints F G V) K (congrArg Label.c h))

set_option maxHeartbeats 800000 in
private theorem sum_fiber {α β : Type*} {label : α → β} (hinj : Function.Injective label)
    (s : Set α) (r : β → ℝ) (t : ℝ) (c : β → ℂ)
    (hc : Summable (fun j : label '' s => ‖c j.val‖)) :
    let term := fun i : {a // a ∈ s ∧ r (label a) = t} => c (label i.val)
    Summable (fun i => ‖term i‖) ∧
      HasSum term (∑' j : {b // b ∈ label '' s ∧ r b = t}, c j.val) := by
  let X := {a // a ∈ s ∧ r (label a) = t}
  let Y := {b // b ∈ label '' s ∧ r b = t}
  let e : X → Y := fun i => ⟨label i.val, ⟨i.val, i.property.1, rfl⟩, i.property.2⟩
  have he : Function.Bijective e := by
    constructor
    · intro i j h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
    · rintro ⟨b, ⟨a, ha, rfl⟩, ht⟩
      exact ⟨⟨a, ha, ht⟩, rfl⟩
  let forget : Y → label '' s := fun j => ⟨j.val, j.property.1⟩
  have hf : Function.Injective forget := by
    intro i j h
    exact Subtype.ext (congrArg (fun j : label '' s => j.val) h)
  have hY : Summable (fun j : Y => ‖c j.val‖) := hc.comp_injective hf
  have hs : Summable (fun j : Y => c j.val) := Summable.of_norm hY
  have heq := Equiv.hasSum_iff (f := fun j : Y => c j.val)
    (a := ∑' j : Y, c j.val) (Equiv.ofBijective e he)
  exact ⟨hY.comp_injective he.1, heq.mpr hs.hasSum⟩

theorem fixedRadius : FixedRadiusStatement := by
  intro F _ _ G _ _ d hsmooth L V K _ pairs hG A _ _ _ _ _ B κ levi HP _ _ _ HQ _ _ _ P _ _ f hf
  have hi := heckeLabel_injective hsmooth V K
  refine ⟨hi, ?_⟩
  intro bound radius t
  apply sum_fiber hi pairs (fun s => radius s.ν) t (fun s => coefficient s L V B P hf 0)
  refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) bound.2
  rw [coefficient_zero]
  exact norm_integral_le_integral_norm _

end Langlands.Stabilization.Spectral
