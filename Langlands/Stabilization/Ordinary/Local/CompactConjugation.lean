import Langlands.Endoscopy.Global.LocalTests

/-! # Compact conjugation averages of local central-character tests -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe u

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

/-- Pullback by conjugation on a component at a finite place. -/
def conjugateTest {F : Type} [Field F] [NumberField F] {v : FinitePlace F}
    {H : LocalTestData (Sum.inr v : Place F)} (i : H.I) [IsTopologicalGroup (H.C i).points]
    (y : (H.C i).points) : H.componentTests i →ₗ[ℂ] H.componentTests i where
  toFun f := ⟨fun x => f.val (y⁻¹ * x * y), by
    obtain ⟨hlc, heq, K, hK, hsup⟩ := f.property
    have hcomm (z : H.Z) (x) : y⁻¹ * (H.embed i z * x) * y = H.embed i z * (y⁻¹ * x * y) := by
      rw [← mul_assoc, (H.central i z y⁻¹).eq.symm, mul_assoc, mul_assoc, mul_assoc]
    have hc (z w : (H.C i).points) : Continuous fun x : (H.C i).points => z * x * w :=
      (continuous_const.mul continuous_id).mul continuous_const
    refine ⟨IsLocallyConstant.comp_continuous hlc (hc y⁻¹ y), fun z x => ?_,
      (fun x => y * x * y⁻¹) '' K, hK.image (hc y y⁻¹), ?_⟩
    · exact (congrArg f.val (hcomm z x)).trans (heq z _)
    · intro x hx
      obtain ⟨z, hz⟩ := hsup _ hx
      refine ⟨z, _, hz, ?_⟩
      rw [← hcomm]
      simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The conjugation action on these tests is smooth. Its restriction to a
compact subgroup has finite orbits and admits an invariant average preserving
all invariant linear images and vanishing on any orbit where the test vanishes. -/
def CompactConjugationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (H : LocalTestData (Sum.inr v : Place F)) (i : H.I) [IsTopologicalGroup (H.C i).points],
    let T := conjugateTest (H := H) i
    ∀ f : H.componentTests i,
      (T 1 f = f) ∧ (∀ y z, T y (T z f) = T (y * z) f) ∧
      IsLocallyConstant (fun y => T y f) ∧
      ∀ K : Subgroup (H.C i).points, IsCompact (K : Set (H.C i).points) →
        (Set.range (fun k : K => T k.val f)).Finite ∧
        ∃ b : H.componentTests i, (∀ k ∈ K, T k b = b) ∧
          (∀ x, (∀ k ∈ K, (T k f).val x = 0) → b.val x = 0) ∧
          ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (q : H.componentTests i →ₗ[ℂ] V),
            (∀ k ∈ K, q (T k f) = q f) → q b = q f

end Langlands.Stabilization.Ordinary.Local
