import Langlands.Stabilization.Local.WeightedReal.RealNormalization
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower

/-! # Compatibility of the two orbital normalizations on a real component -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G}

/-- Both factors are nonzero on every strongly regular index. -/
theorem realNormalization_ne_zero [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom G.X.hom] (D : SourceData α) (N : ArchIntegrals.Neutral D) (p : Regular α) :
    realNormalization D N p ≠ 0 := by
  have hm := (N.model p).semisimple.movingDet_ne_zero D.reductive D.finiteOrder
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (pow_pos (norm_pos_iff.mpr hm) _)).ne') (ArchIntegrals.index_ne_zero D N p)

/-- Identify the class fibre defined by a commuting Jordan decomposition
with the corresponding set of the geometric transfer construction. -/
theorem realClassFibre_eq_overSemisimple (α : G ≅ G) (s : rationalPoints G) :
    realClassFibre α s = overSemisimple α (realOrbit α s) := by
  ext x
  constructor
  · rintro ⟨t, ht, hs, u, hu, he, rfl⟩
    exact ⟨t, ht, hs, u, he, hu, rfl⟩
  · rintro ⟨t, ht, hs, u, he, hu, rfl⟩
    exact ⟨t, ht, hs, u, hu, he, rfl⟩

private theorem orbit_eq (α : G ≅ G) :
    realOrbit α = fun x => {y | (rationalTwist α).IsConjugate ⊤ x y} := by
  funext x
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, Subgroup.mem_top _, rfl⟩
  · rintro ⟨z, _, rfl⟩
    exact ⟨z, rfl⟩

private theorem kernel_rescale {X J : Type*} [AddCommGroup X] [Module ℂ X]
    (u v : J → X →ₗ[ℂ] ℂ) (c : J → ℂ) (hc : ∀ i, c i ≠ 0)
    (hv : ∀ i x, v i x = c i * u i x) :
    (⨅ i, LinearMap.ker (u i)) = ⨅ i, LinearMap.ker (v i) := by
  ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, hv, mul_eq_zero, hc, false_or]

/-- Scaling each row by its own nonzero scalar preserves the span of those
rows that define continuous forms, even without a continuity hypothesis. -/
private theorem span_rescale {X J : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (u v : J → X →ₗ[ℂ] ℂ) (c : J → ℂ) (hc : ∀ i, c i ≠ 0)
    (hv : ∀ i x, v i x = c i * u i x) (S : Set J) :
    Submodule.span ℂ {δ : X →L[ℂ] ℂ | ∃ i ∈ S, δ.toLinearMap = u i} =
      Submodule.span ℂ {δ : X →L[ℂ] ℂ | ∃ i ∈ S, δ.toLinearMap = v i} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro δ ⟨i, hi, hd⟩
    have he : (c i • δ).toLinearMap = v i := by
      apply LinearMap.ext
      intro x
      change c i * δ.toLinearMap x = _
      rw [hd, hv]
    rw [← inv_smul_smul₀ (hc i) δ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, he⟩)
  · apply Submodule.span_le.mpr
    rintro δ ⟨i, hi, hd⟩
    have he : ((c i)⁻¹ • δ).toLinearMap = u i := by
      apply LinearMap.ext
      intro x
      change (c i)⁻¹ * δ.toLinearMap x = _
      rw [hd, hv, inv_mul_cancel_left₀ (hc i)]
    rw [← smul_inv_smul₀ (hc i) δ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, he⟩)

set_option maxHeartbeats 1600000 in
theorem realNormalizationComparison : RealNormalizationStatement := by
  intro h G _ _ _ α V _ _ _ _ _ D N
  let k := ArchIntegrals.source_converges D V h
  let A := realArchOrbital V D h
  let B := ArchIntegrals.invariant D N V k
  have hc := realNormalization_ne_zero D N
  have he (p : Regular α) (f : A.tests.Test) :
      B.tests.orbital p f = realNormalization D N p * A.tests.orbital p f := rfl
  have hk : A.tests.kernel = B.tests.kernel :=
    kernel_rescale (fun p : Regular α => A.tests.orbital p)
      (fun p => B.tests.orbital p) _ hc he
  let e : A.Q ≃ₗ[ℂ] B.Q := Submodule.quotEquivOfEq _ _ hk
  have hproj (f : A.tests.Test) : e (A.proj f) = B.proj f :=
    Submodule.quotEquivOfEq_mk _ _ hk f
  have eval (p : Regular α) (y : A.Q) :
      B.tests.eval p (e y) = realNormalization D N p * A.tests.eval p y := by
    obtain ⟨f, rfl⟩ := A.proj_surjective y
    rw [hproj]
    exact he p f
  refine ⟨hc, hk, e, hproj, eval, ?_, ?_⟩
  · exact span_rescale (fun p : Regular α => A.tests.eval p)
      (fun p => (B.tests.eval p).comp e.toLinearMap) _ hc eval
  · intro δ ε hδε
    have hs (S : Set (rationalPoints G)) : δ ∈ A.supported S ↔ ε ∈ B.supported S := by
      constructor
      · intro hd f hf
        exact (congrArg ε (hproj f).symm).trans ((hδε (A.proj f)).trans (hd f hf))
      · intro hd f hf
        rw [← hδε, hproj]
        exact hd f hf
    refine ⟨hs, fun s => ?_⟩
    have hg : δ ∈ A.geometric (realOrbit α) ↔ ε ∈ B.geometric (realOrbit α) := by
      constructor
      · rintro ⟨t, ht, hδ⟩
        exact ⟨t, ht, (hs _).mp hδ⟩
      · rintro ⟨t, ht, hε⟩
        exact ⟨t, ht, (hs _).mpr hε⟩
    change (δ ∈ A.geometric (realOrbit α) ∧ δ ∈ A.supported (realClassFibre α s)) ↔
      (ε ∈ B.geometric (fun x => {y | (rationalTwist α).IsConjugate ⊤ x y}) ∧
        ε ∈ B.supported (overSemisimple α (realOrbit α s)))
    rw [hg, hs, realClassFibre_eq_overSemisimple, orbit_eq]
    rfl

end Langlands.Stabilization.Local.WeightedReal
