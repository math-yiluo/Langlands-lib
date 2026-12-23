import Langlands.Stabilization.Ordinary.Spectral.OrbitalSlice

/-! Evaluate auxiliary discrete terms on matching stable classes. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1700000

open scoped Classical
open Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

open DiscreteDomain AdelicDiscrete

universe w u v z
variable {F : Type} [Field F] [NumberField F]

namespace Link

variable {X Y : Site.{w} F} {c : ProperClass X.S} (E : Link X c Y)

/-- A finite-level matching pair representing a specified adelic test. -/
structure Matching (x : X.Test) where
  level : E.levels.I
  f : E.setup.source.At (E.levels.places level)
  g : E.setup.target.At (E.levels.places level)
  source : (E.levels.source level).adelic f = x
  transfer : IsTransferAt E.transfer (E.levels.places level) f g

theorem nonempty_matching (x : X.Test) : Nonempty (E.Matching x) := by
  obtain ⟨j, f, hf⟩ := E.valid.covers x
  obtain ⟨g, hg⟩ := E.transfer.existsAt E.valid.transfer (E.levels.outside j) f
  exact ⟨⟨j, f, g, hf, hg⟩⟩

end Link

namespace Diagram

variable {ι : Type u} (A : Diagram.{w,u} F ι) (i : ι)

/-- Geometric models on the auxiliary groups with their regular row comparisons. -/
structure Auxiliary where
  model : ∀ c j, Model ((A.link i c).levels.targetLevel j)
  regular : ∀ c j, (model c j).basis.stablyNull = (model c j).basis.regularStableKernel
  compares : ∀ c j, (A.link i c).levels.Compares j (model c j)

namespace Auxiliary

variable {A i} (B : A.Auxiliary i) {P : Parameters.{w,u,v} A} (R : P.Radii) (t : ℝ)

/-- Individual comparisons on the unstable tests of the proper auxiliary groups. -/
def Vanishes : Prop := ∀ c j, R.Vanishes (A.link i c).target_quasi
  (t + (A.link i c).shift) (B.model c j)

namespace Vanishes

variable {B R t} (h : B.Vanishes R t) {Λ : Type z}

include h in
theorem sliceNull (ht : 0 ≤ t) (p : P.Ω i → Λ) (ω : Λ) : P.SliceNull i p ω t := by
  intro c
  refine ((A.link i c).levels.kernel_le_iff _).mpr fun j g hg => ?_
  have hu := (A.link i c).levels.unstable_of_null j (B.model c j) (B.regular c j)
    (B.compares c j) g hg
  exact LinearMap.mem_ker.mp ((h c j).grouped (add_nonneg ht (A.link i c).shift.coe_nonneg)
    (p ∘ P.push i c) ω hu)

include h in
theorem lowerNull (ht : 0 ≤ t) : A.LowerNull i t :=
  P.lowerNull_of_slices i id t (h.sliceNull ht id)

variable (ht : 0 ≤ t) (c : ProperClass (A.site i).S) {x : (A.site i).Test}
  (m : (A.link i c).Matching x)

/-- Evaluate on the projected geometric class of a matching target tensor. -/
def value : ℂ :=
  (h c m.level).distribution (add_nonneg ht (A.link i c).shift.coe_nonneg)
    ((B.model c m.level).stableClass.rangeRestrict (((A.link i c).levels.target m.level).atLevel m.g))

theorem value_eq : h.value ht c m = A.transferred i c t x := by
  rw [value, Parameters.Radii.Vanishes.distribution_apply]
  exact ((A.transferred_match i t (h.lowerNull ht) c m.level m.transfer).symm.trans
    (congrArg (A.transferred i c t) m.source))

/-- The grouped version before multiplication by the elliptic coefficient. -/
def sliceValue (p : P.Ω i → Λ) (ω : Λ) : ℂ :=
  (h c m.level).slice (add_nonneg ht (A.link i c).shift.coe_nonneg) (p ∘ P.push i c) ω
    ((B.model c m.level).stableClass.rangeRestrict (((A.link i c).levels.target m.level).atLevel m.g))

theorem sliceValue_eq (p : P.Ω i → Λ) (ω : Λ) :
    h.sliceValue ht c m p ω = P.auxiliarySlice i p ω t c ((A.link i c).valid.representative x) := by
  rw [sliceValue, Parameters.Radii.Vanishes.slice_apply]
  exact ((P.slice_match i p ω t (h.sliceNull ht p ω) c m.level m.transfer).symm.trans
    (congrArg ((P.auxiliarySlice i p ω t c).comp (A.link i c).valid.representative) m.source))

theorem hasSum_sliceValue (p : P.Ω i → Λ) :
    HasSum (fun ω => h.sliceValue ht c m p ω) (h.value ht c m) :=
  (h c m.level).hasSum_slice (add_nonneg ht (A.link i c).shift.coe_nonneg) (p ∘ P.push i c) _

variable (matchesAt : ∀ d, (A.link i d).Matching x)

theorem hasSum_value :
    HasSum (fun d : ProperClass (A.site i).S => ((A.site i).S.iota d.val : ℂ) *
      h.value ht d (matchesAt d)) (A.proper i t x) := by
  simp only [h.value_eq]
  exact A.proper_hasSum i t x

theorem properSlice_eq (p : P.Ω i → Λ) (ω : Λ) :
    P.properSlice i p ω t x = ∑ d ∈ A.active i x, ((A.site i).S.iota d.val : ℂ) *
      h.sliceValue ht d (matchesAt d) p ω := by
  simp only [h.sliceValue_eq]
  exact A.combine_apply i (P.auxiliarySlice i p ω t) x

end Vanishes
end Auxiliary
end Diagram
end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
