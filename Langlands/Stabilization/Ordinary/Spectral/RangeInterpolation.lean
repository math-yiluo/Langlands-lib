import Langlands.Stabilization.Ordinary.Spectral.IntegratedInterpolation
import Langlands.Stabilization.Ordinary.Spectral.CompactProducts

/-! Interpolation on the actual ranges of a compact test. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

open MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical CompactlySupported InnerProductSpace

namespace Langlands.Stabilization.Ordinary.Spectral.UnitaryOrbit

section Range

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E)

def gram : Module.End ℂ A.range :=
  A.toLinearMap.rangeRestrict.comp (A.adjoint.toLinearMap.comp A.range.subtype)

theorem gram_injective : Function.Injective (gram A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hk : v.val ∈ (A.comp A.adjoint).ker :=
    congrArg Subtype.val hv
  rw [ContinuousLinearMap.ker_self_comp_adjoint, ← ContinuousLinearMap.orthogonal_range] at hk
  exact Subtype.ext (inner_self_eq_zero.mp (A.range.inner_right_of_mem_orthogonal v.property hk))

variable [FiniteDimensional ℂ A.range]

def gramEquiv : A.range ≃ₗ[ℂ] A.range :=
  LinearEquiv.ofBijective (gram A) ⟨gram_injective A,
    LinearMap.injective_iff_surjective.mp (gram_injective A)⟩

theorem gram_project (x : E) :
    (gramEquiv A (A.range.orthogonalProjectionOnto x)).val = A (A.adjoint x) := by
  have h := A.range.sub_starProjection_mem_orthogonal x
  rw [ContinuousLinearMap.orthogonal_range, LinearMap.mem_ker, map_sub,
    sub_eq_zero] at h
  exact congrArg A h.symm

private def adjust (T : Module.End ℂ A.range) : Module.End ℂ A.range :=
  (gramEquiv A).symm.toLinearMap.comp (T.comp (gramEquiv A).symm.toLinearMap)

theorem adjust_apply (T : Module.End ℂ A.range) (B : E →L[ℂ] E)
    (h : ∀ x : A.range, A.range.orthogonalProjectionOnto (B x.val) = adjust A T x)
    (x : A.range) : A (A.adjoint (B (A (A.adjoint x.val)))) = (T x).val := by
  let e := gramEquiv A
  change A (A.adjoint (B (e x).val)) = _
  rw [← gram_project, h]
  change (e (e.symm (T (e.symm (e x))))).val = _
  rw [e.apply_symm_apply, e.symm_apply_apply]

end Range

universe u v
variable {G : Type u} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (dg : Measure G) [IsFiniteMeasureOnCompacts dg]
    {X : Type*} (r : X → UnitaryClass.{u,v} G) (k : C_c(G, ℂ))

abbrev imageSpace (a : X) := ((r a).integratedLinear dg k).range

theorem corner_mem (a : X) (f : C_c(G, ℂ)) (x : Space r a) :
    corner dg (r a) k f x ∈ imageSpace dg r k a :=
  ⟨((r a).integratedLinear dg k).adjoint
    ((r a).integratedLinear dg f (positive dg (r a) k x)), rfl⟩

variable [LocallyCompactSpace G] [T2Space G] [dg.IsOpenPosMeasure]

/-- Fix the two outer factors and interpolate by varying only the middle test. -/
theorem corner_interpolate (hr : Function.Injective r)
    (hfin : ∀ a, FiniteDimensional ℂ (imageSpace dg r k a)) (s : Finset X)
    (T : ∀ a, Module.End ℂ (imageSpace dg r k a)) :
    ∃ f : C_c(G, ℂ), ∀ a ∈ s, ∀ x : imageSpace dg r k a,
      corner dg (r a) k f x.val = (T a x).val := by
  obtain ⟨f,hf⟩ := compact_interpolate dg r (imageSpace dg r k) hr s
    (fun a => adjust ((r a).integratedLinear dg k) (T a))
  exact ⟨f, fun a ha => adjust_apply ((r a).integratedLinear dg k) (T a)
    ((r a).integratedLinear dg f) (fun x => DFunLike.congr_fun (hf a ha) x)⟩

end Langlands.Stabilization.Ordinary.Spectral.UnitaryOrbit
