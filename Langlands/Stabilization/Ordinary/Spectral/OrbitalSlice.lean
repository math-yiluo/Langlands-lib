import Langlands.Stabilization.Ordinary.Spectral.DiscreteOrbital
import Langlands.Stabilization.Ordinary.Spectral.SliceComparison

/-! Descent to the geometric stable quotient at a projected level. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

open scoped Classical
open Langlands.Global Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

universe w u v z
variable {F : Type} [Field F] [NumberField F]

namespace DiscreteDomain.Model

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} {L : D.Level} (M : Model L)

/-- Image in the quotient by geometric stable nullity. -/
def stableClass : L.Tests →ₗ[ℂ] (M.tests.space ⧸ M.basis.stablyNull) :=
  M.basis.stablyNull.mkQ.comp M.realize

theorem stableClass_eq_zero (f : L.Tests) : M.stableClass f = 0 ↔ f ∈ M.unstable :=
  Submodule.Quotient.mk_eq_zero _

/-- Descend to precisely the classes of projected functions. -/
def descend (s : L.Tests →ₗ[ℂ] ℂ) (_h : M.unstable ≤ LinearMap.ker s) :
    M.stableClass.range →ₗ[ℂ] ℂ :=
  s.comp (M.stableClass.rangeRestrict.exists_rightInverse_of_surjective
    M.stableClass.range_rangeRestrict).choose

theorem descend_apply (s : L.Tests →ₗ[ℂ] ℂ) (h : M.unstable ≤ LinearMap.ker s) (f : L.Tests) :
    M.descend s h (M.stableClass.rangeRestrict f) = s f := by
  let sec := M.stableClass.rangeRestrict.exists_rightInverse_of_surjective
    M.stableClass.range_rangeRestrict
  have he : M.stableClass (sec.choose (M.stableClass.rangeRestrict f)) = M.stableClass f :=
    congrArg Subtype.val (DFunLike.congr_fun sec.choose_spec (M.stableClass.rangeRestrict f))
  apply sub_eq_zero.mp
  change s (sec.choose (M.stableClass.rangeRestrict f)) - s f = 0
  rw [← map_sub]
  exact LinearMap.mem_ker.mp (h ((M.stableClass_eq_zero _).mp (by rw [map_sub, he, sub_self])))

theorem descend_unique (s : L.Tests →ₗ[ℂ] ℂ) (h : M.unstable ≤ LinearMap.ker s)
    (d : M.stableClass.range →ₗ[ℂ] ℂ) (hd : ∀ f, d (M.stableClass.rangeRestrict f) = s f) :
    d = M.descend s h := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := LinearMap.range_eq_top.mp M.stableClass.range_rangeRestrict x
  exact (hd f).trans (M.descend_apply s h f).symm

end DiscreteDomain.Model

namespace DiscreteInduction.Diagram.Parameters.Radii

open DiscreteDomain AdelicDiscrete

variable {ι : Type u} {A : Diagram.{w,u} F ι} {P : Parameters.{w,u,v} A} (R : P.Radii)
  {i : ι} (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (t : ℝ)
  {L : (A.site i).data.Level} (M : Model L)

/-- The individual comparison on the projected preimage of the geometric
unstable tests at one level and radius, as in STF III (9.2). -/
def Vanishes : Prop := ∀ f ∈ M.unstable, ∀ ν, R.height i ν = t →
  P.stableSliceAt i hq t L f ν = 0

namespace Vanishes

variable {R hq t M} (h : R.Vanishes hq t M) {Λ : Type z}

include h in
theorem single (ht : 0 ≤ t) (f : L.Tests) (hf : f ∈ M.unstable) (ν : P.Ω i) :
    P.residualSlice i id ν t (extend L f) = 0 := by
  by_cases hν : R.height i ν = t
  · exact h f hf ν hν
  rw [R.residual_zero i t ht ν hν]
  rfl

include h in
theorem grouped (ht : 0 ≤ t) (p : P.Ω i → Λ) (ω : Λ) :
    M.unstable ≤ LinearMap.ker ((P.residualSlice i p ω t).comp (extend L)) := by
  intro f hf
  apply LinearMap.mem_ker.mpr
  refine (P.residualSlice_fibre i id p ω t (extend L f)).unique ?_
  exact hasSum_zero.congr_fun fun ν => h.single ht f hf ν.val

include h in
theorem total (ht : 0 ≤ t) :
    M.unstable ≤ LinearMap.ker ((A.stable i hq t).comp (extend L)) := by
  intro f hf
  exact R.stable_eq_zero i hq t ht L f (h f hf)

/-- The grouped slice on the image of the stable class map. -/
def slice (ht : 0 ≤ t) (p : P.Ω i → Λ) (ω : Λ) : M.stableClass.range →ₗ[ℂ] ℂ :=
  M.descend _ (h.grouped ht p ω)

/-- The full distribution at the given radius on the same image. -/
def distribution (ht : 0 ≤ t) : M.stableClass.range →ₗ[ℂ] ℂ := M.descend _ (h.total ht)

theorem slice_apply (ht : 0 ≤ t) (p : P.Ω i → Λ) (ω : Λ) (f : L.Tests) :
    h.slice ht p ω (M.stableClass.rangeRestrict f) = P.residualSlice i p ω t (extend L f) :=
  M.descend_apply _ (h.grouped ht p ω) f

theorem distribution_apply (ht : 0 ≤ t) (f : L.Tests) :
    h.distribution ht (M.stableClass.rangeRestrict f) = A.stableAt i hq t L f :=
  M.descend_apply _ (h.total ht) f

theorem hasSum_slice (ht : 0 ≤ t) (p : P.Ω i → Λ) (x : M.stableClass.range) :
    HasSum (fun ω => h.slice ht p ω x) (h.distribution ht x) := by
  obtain ⟨f, rfl⟩ := LinearMap.range_eq_top.mp M.stableClass.range_rangeRestrict x
  simp only [h.slice_apply, h.distribution_apply]
  exact P.hasSum_residualSlice i p t (extend L f)

theorem hasSum_radius (ht : 0 ≤ t) (x : M.stableClass.range) :
    HasSum (fun ν : {ν // R.height i ν = t} => h.slice ht id ν.val x) (h.distribution ht x) := by
  obtain ⟨f, rfl⟩ := LinearMap.range_eq_top.mp M.stableClass.range_rangeRestrict x
  simp only [h.slice_apply, h.distribution_apply]
  exact R.hasSum_stable i hq t ht L f

end Vanishes
end DiscreteInduction.Diagram.Parameters.Radii
end Langlands.Stabilization.Ordinary.Spectral
