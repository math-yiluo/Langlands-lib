import Langlands.Endoscopy.LieGlobal.OrbitalPoisson
import Langlands.Endoscopy.LieGlobal.LieOrbitalProof
import Langlands.Endoscopy.LieGlobal.LieOrbitProof
import Langlands.Endoscopy.LieGlobal.IntegratedPoissonProof

/-! # Summing over any family of contributing rational classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme

universe u v

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]

/-- The orbit relation uses rational group points. -/
def rationalLieOrbits (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] :
    Setoid (Additive (lieKernel G k)) where
  r X Y := ∃ a : RationalGroupPoints k G, adjoint G k a X = Y
  iseqv := {
    refl := fun X => ⟨1, by rw [map_one]; rfl⟩
    symm := by
      rintro X _ ⟨a, rfl⟩
      exact ⟨a⁻¹, by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl⟩
    trans := by
      rintro X _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨b * a, by rw [map_mul]; rfl⟩ }

local notation "V" => Additive (lieKernel G k)
local notation "H" => normOneSubgroup k G

set_option maxHeartbeats 800000 in
theorem orbitalExpansion [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    {n : ℕ} (c : Lie.FiniteCoordinates G n) {f : Additive (lieKernel G (Adeles k)) → ℂ}
    (hf : IsLieSchwartz c f)
    (hi : Integrable (lieThetaAbs f) (normOneRationalQuotientHaarMeasure k G)) :
    HasLieOrbitalExpansion.{u,v} f
      (∫ z, lieTheta f z ∂normOneRationalQuotientHaarMeasure k G) := by
  classical
  intro I r hr M
  let B := Quotient (rationalLieOrbits G)
  let π : V → B := Quotient.mk (rationalLieOrbits G)
  let j : I → B := π ∘ r
  have hj : Function.Injective j := fun i l h => hr.1 i l (Quotient.exact h)
  let R : B → V := Function.extend j r Quotient.out
  have hR (i : I) : R (j i) = r i := hj.extend_apply _ _ _
  have hπ (b : B) : π (R b) = b := by
    by_cases hb : ∃ i, j i = b
    · obtain ⟨i, rfl⟩ := hb
      rw [hR]
      rfl
    · rw [show R b = b.out from Function.extend_apply' _ _ _ hb]
      exact Quotient.out_eq b
  have hclass (X : V) (b : B) :
      π X = b ↔ ∃ a : RationalGroupPoints k G, adjoint G k a (R b) = X := by
    constructor
    · intro h
      exact Quotient.exact ((hπ b).trans h.symm)
    · intro h
      have he : π (R b) = π X := Quotient.sound h
      exact he.symm.trans (hπ b)
  obtain ⟨hint, hs⟩ := lieOrbit c hf hi π R hclass
  let J := fun X : V => ∫ q, conjugateValue q.out.val⁻¹ f X ∂lieOrbitMeasure X
  have hzero (b : B) (hb : b ∉ Set.range j) : J (R b) = 0 := by
    have hz (g : H) : conjugateValue g.val⁻¹ f (R b) = 0 := by
      by_contra h
      obtain ⟨i, a, ha⟩ := hr.2 g (R b) h
      exact hb ⟨i, (show π (r i) = π (R b) from Quotient.sound ⟨a, ha⟩).trans (hπ b)⟩
    simp [J, hz]
  have hterm (i : I) := (lieOrbital hG c (r i)).2.2.2 (M i) f hf (by
    have h := hint (j i)
    rw [hR] at h
    exact h)
  refine ⟨fun i => ⟨(hterm i).2.1, (hterm i).1⟩, ?_⟩
  refine ((hj.hasSum_iff hzero).mpr hs).congr_fun fun i => ?_
  symm
  change J (R (j i)) = (M i).term f
  rw [hR]
  exact (hterm i).2.2

theorem orbitalPoisson : OrbitalPoissonStatement.{u,v} := by
  intro k _ _ G _ _ hG n c B hB ψ hψ f hf he he'
  obtain ⟨h, h', heq⟩ := integratedPoisson hG c B hB ψ hψ f hf he he'
  refine ⟨orbitalExpansion hG c hf h.2.2.1, ?_⟩
  rw [← heq]
  exact orbitalExpansion hG c ((lieSchwartz c hf).2 B ψ hψ) h'.2.2.1

end Langlands.Endoscopy.LieGlobal
