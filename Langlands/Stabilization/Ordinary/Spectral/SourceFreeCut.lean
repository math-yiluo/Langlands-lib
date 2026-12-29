import Langlands.Stabilization.Ordinary.Spectral.SourceFreeHeight

/-! # Decomposition under exponential twists modulo torsion -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000

open CategoryTheory Langlands.GroupScheme Langlands.Endoscopy.GeometricTransfer
open scoped CategoryTheory.MonObj Classical Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G)

/-- The height of a point modulo both periods and torsion. -/
def sourceFreeClass (x : rationalPoints X.G) : SourceFreeHeight C :=
  sourceFreeProjection C (sourceHeightClass C x)

variable (a : SourceFreeHeight C)

/-- Keep the whole fibre over a height modulo torsion. -/
def sourceFreeCut : Module.End ℂ C.compactTests :=
  sourceHeightScale C hα (fun q => if sourceFreeProjection C q = a then 1 else 0)

theorem sourceFreeCut_apply (f : C.compactTests) (x : rationalPoints X.G) :
    (sourceFreeCut C hα a f).val.val x = if sourceFreeClass C x = a then f.val.val x else 0 := by
  rw [sourceFreeCut, sourceHeightScale_apply, sourceFreeClass]
  split <;> simp

theorem sourceFreeCut_support (f : C.compactTests) {x : rationalPoints X.G}
    (hx : sourceFreeClass C x ≠ a) : (sourceFreeCut C hα a f).val.val x = 0 := by
  rw [sourceFreeCut_apply, ite_eq_right hx]

theorem finite_sourceFreeClasses (f : C.compactTests) :
    (sourceFreeClass C '' Function.support f.val.val).Finite := by
  rw [show sourceFreeClass C = sourceFreeProjection C ∘ sourceHeightClass C from rfl, Set.image_comp]
  exact (finite_sourceHeightClasses C f).image _

theorem sourceFreeCut_sum (f : C.compactTests) {s : Finset (SourceFreeHeight C)}
    (hs : sourceFreeClass C '' Function.support f.val.val ⊆ s) :
    ∑ r ∈ s, sourceFreeCut C hα r f = f := by
  refine Subtype.ext (Subtype.ext (funext fun x => ?_))
  let ev : C.compactTests →ₗ[ℂ] ℂ :=
    (LinearMap.proj x).comp ((twistedHeight X.α).ac.subtype.comp C.compactTests.subtype)
  change ev (∑ r ∈ s, sourceFreeCut C hα r f) = f.val.val x
  rw [map_sum, Finset.sum_eq_single (sourceFreeClass C x)]
  · exact (sourceFreeCut_apply C hα _ f x).trans (ite_eq_left rfl)
  · exact fun r _ hr => sourceFreeCut_support C hα r f (Ne.symm hr)
  · intro hn
    have hx : f.val.val x = 0 := by
      by_contra he
      exact hn (hs ⟨x, he, rfl⟩)
    exact (sourceFreeCut_apply C hα _ f x).trans ((ite_eq_left rfl).trans hx)

/-- Twist a distribution by the exponential of a real additive height parameter. -/
def sourceExpTwist (l : SourceFreeHeight C →+ ℝ) : Module.End ℂ (Distribution (rationalPoints X.G)) :=
  sourceDistributionTwist C (Circle.toUnits.comp
    (expHeightCharacter (l.comp (sourceFreeProjection C).toAddMonoidHom)))

theorem fullSourceRow_exp_of_support (U : Distribution (rationalPoints X.G))
    (l : SourceFreeHeight C →+ ℝ) (f : C.compactTests)
    (hf : ∀ x, sourceFreeClass C x ≠ a → f.val.val x = 0) :
    fullSourceRow C hα (sourceExpTwist C l U) f =
      (Circle.exp (l a) : ℂ) * fullSourceRow C hα U f := by
  have he : sourceHeightScale C hα (fun q => Circle.exp (l (sourceFreeProjection C q))) f =
      (Circle.exp (l a) : ℂ) • f := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    rw [sourceHeightScale_apply]
    change (Circle.exp (l (sourceFreeClass C x)) : ℂ) * f.val.val x =
      (Circle.exp (l a) : ℂ) * f.val.val x
    by_cases hx : sourceFreeClass C x = a
    · rw [hx]
    · rw [hf x hx, mul_zero, mul_zero]
  rw [sourceExpTwist, fullSourceRow_twist, LinearMap.comp_apply]
  change fullSourceRow C hα U (sourceHeightScale C hα
    (fun q => Circle.exp (l (sourceFreeProjection C q))) f) = _
  rw [he, map_smul, smul_eq_mul]

theorem fullSourceRow_freeCut_zero (U : Distribution (rationalPoints X.G)) (f : C.compactTests)
    (hf : ∀ l, fullSourceRow C hα (sourceExpTwist C l U) f = 0) :
    fullSourceRow C hα U (sourceFreeCut C hα a f) = 0 := by
  let s := insert a (finite_sourceFreeClasses C f).toFinset
  have hs : sourceFreeClass C '' Function.support f.val.val ⊆ s :=
    fun _ h => Finset.mem_insert_of_mem ((finite_sourceFreeClasses C f).mem_toFinset.mpr h)
  refine (linearIndependent_iff'.mp (sourceFreeHeight_independent C)) s
    (fun b => fullSourceRow C hα U (sourceFreeCut C hα b f)) ?_ a (Finset.mem_insert_self _ _)
  funext l
  rw [Finset.sum_apply, Pi.zero_apply]
  have hz := hf l.toAdd
  rw [← sourceFreeCut_sum C hα f hs, map_sum] at hz
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) hz
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, fullSourceRow_exp_of_support C hα b U l.toAdd _
    (fun _ hx => sourceFreeCut_support C hα b f hx)]
  rfl

variable (outside : Set (Distribution (rationalPoints X.G)))

/-- The spectral kernel at a fixed height modulo torsion. -/
def sourceFreeComponent : Submodule ℂ C.compactTests where
  carrier := {f | (∀ x, sourceFreeClass C x ≠ a → f.val.val x = 0) ∧
    f ∈ sourceSpectralTests C (fullSourceRow C hα '' outside)}
  zero_mem' := ⟨fun _ _ => rfl, Submodule.zero_mem _⟩
  add_mem' := by
    rintro f g ⟨hf, h₁⟩ ⟨hg, h₂⟩
    refine ⟨fun x hx => ?_, Submodule.add_mem _ h₁ h₂⟩
    change f.val.val x + g.val.val x = 0
    rw [hf _ hx, hg _ hx, add_zero]
  smul_mem' := by
    rintro c f ⟨hf, h₁⟩
    refine ⟨fun x hx => ?_, Submodule.smul_mem _ c h₁⟩
    change c * f.val.val x = 0
    rw [hf _ hx, mul_zero]

theorem sourceFreeCut_mem (ho : ∀ l, ∀ U ∈ outside, sourceExpTwist C l U ∈ Submodule.span ℂ outside)
    {f : C.compactTests} (hf : f ∈ sourceSpectralTests C (fullSourceRow C hα '' outside)) :
    sourceFreeCut C hα a f ∈ sourceFreeComponent C hα a outside := by
  refine ⟨fun _ hx => sourceFreeCut_support C hα a f hx, (mem_sourceSpectralTests C).mpr ?_⟩
  rintro _ ⟨U, hu, rfl⟩
  have hs : Submodule.span ℂ outside ≤ LinearMap.ker ((LinearMap.applyₗ f).comp (fullSourceRow C hα)) :=
    Submodule.span_le.mpr fun u h => (mem_sourceSpectralTests C).mp hf _ ⟨u, h, rfl⟩
  exact fullSourceRow_freeCut_zero C hα a U f (fun l => hs (ho l U hu))

theorem sourceSpectralTests_eq_iSup_free
    (ho : ∀ l, ∀ U ∈ outside, sourceExpTwist C l U ∈ Submodule.span ℂ outside) :
    sourceSpectralTests C (fullSourceRow C hα '' outside) = ⨆ b, sourceFreeComponent C hα b outside := by
  apply le_antisymm
  · intro f hf
    rw [← sourceFreeCut_sum C hα f (s := (finite_sourceFreeClasses C f).toFinset)
      (fun _ hx => (finite_sourceFreeClasses C f).mem_toFinset.mpr hx)]
    exact Submodule.sum_mem _ fun b _ => Submodule.mem_iSup_of_mem b
      (sourceFreeCut_mem C hα b outside ho hf)
  · exact iSup_le fun _ _ hf => hf.2

end Langlands.Stabilization.Ordinary.Spectral
