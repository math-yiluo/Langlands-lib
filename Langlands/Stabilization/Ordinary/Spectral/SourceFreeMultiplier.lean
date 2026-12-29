import Langlands.Stabilization.Ordinary.Spectral.SourceFreeTransform

/-! # Paley–Wiener images and multipliers at a height modulo torsion -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2300000

open CategoryTheory MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Classical Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

open CentralTranslation

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G)
  (a : SourceFreeHeight C)

/-- If the evaluations on all exponential twists have one frequency,
cutting at that frequency preserves the untwisted evaluation. -/
theorem fullSourceRow_freeCut_of_eigen (U : Distribution (rationalPoints X.G))
    (f : C.compactTests) (hf : ∀ l : SourceFreeHeight C →+ ℝ,
      fullSourceRow C hα (sourceExpTwist C l U) f =
        (Circle.exp (l a) : ℂ) * fullSourceRow C hα U f) :
    fullSourceRow C hα U (sourceFreeCut C hα a f) = fullSourceRow C hα U f := by
  let s := insert a (finite_sourceFreeClasses C f).toFinset
  have ha : a ∈ s := Finset.mem_insert_self _ _
  have hs : sourceFreeClass C '' Function.support f.val.val ⊆ s :=
    fun _ h => Finset.mem_insert_of_mem ((finite_sourceFreeClasses C f).mem_toFinset.mpr h)
  let R := fullSourceRow C hα U
  have he : ∑ b ∈ s, (R (sourceFreeCut C hα b f) - if b = a then R f else 0) •
      (heightFrequency b : Multiplicative (SourceFreeHeight C →+ ℝ) → ℂ) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul,
      Finset.sum_ite_eq', ite_eq_left ha]
    apply sub_eq_zero.mpr
    funext l
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    change _ = (Circle.exp (l.toAdd a) : ℂ) * R f
    rw [show R f = fullSourceRow C hα U f from rfl, ← hf]
    conv_rhs => rw [← sourceFreeCut_sum C hα f hs, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, fullSourceRow_exp_of_support C hα b U l.toAdd _
      (fun _ hx => sourceFreeCut_support C hα b f hx)]
    rfl
  have h := (linearIndependent_iff'.mp (sourceFreeHeight_independent C)) s
    (fun b => R (sourceFreeCut C hα b f) - if b = a then R f else 0) he a ha
  rw [ite_eq_left rfl] at h
  exact sub_eq_zero.mp h

variable {Y W : Type} [Group W] [MulAction W Y]
  (outside : Set (Distribution (rationalPoints X.G))) (φ : Y → Distribution (rationalPoints X.G))
  (u : (SourceFreeHeight C →+ ℝ) → Y → Y) (P : Subalgebra ℂ (Y → ℂ))

/-- A transform image description before restricting the support in height. -/
def SourcePaleyWiener (W : Type) [Group W] [MulAction W Y] : Prop :=
  ∀ p : Y → ℂ, (∃ f ∈ sourceSpectralTests C (fullSourceRow C hα '' outside),
    ∀ y, fullSourceRow C hα (φ y) f = p y) ↔ p ∈ P ∧ ∀ (w : W) y, p (w • y) = p y

/-- Elements of the transform algebra invariant under the ambient twists. -/
def sourceRelativeAlgebra : Subalgebra ℂ (Y → ℂ) where
  carrier := {p | p ∈ P ∧ ∀ l y, p (u l y) = p y}
  mul_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    exact ⟨P.mul_mem hp hq, fun l y => congrArg₂ (· * ·) (hp' l y) (hq' l y)⟩
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    exact ⟨P.add_mem hp hq, fun l y => congrArg₂ (· + ·) (hp' l y) (hq' l y)⟩
  one_mem' := ⟨P.one_mem, fun _ _ => rfl⟩
  zero_mem' := ⟨P.zero_mem, fun _ _ => rfl⟩
  algebraMap_mem' c := ⟨P.algebraMap_mem c, fun _ _ => rfl⟩

namespace SourcePaleyWiener

variable {C hα outside φ P} (h : SourcePaleyWiener C hα outside φ P W)
  (ho : ∀ l, ∀ U ∈ outside, sourceExpTwist C l U ∈ Submodule.span ℂ outside)
  (ht : ∀ l y, φ (u l y) = sourceExpTwist C l (φ y))

include h ho ht in
theorem free_image (p : Y → ℂ) :
    (∃ f, sourceFreeTransform C hα a outside φ f = p) ↔
      (p ∈ P ∧ ∀ (w : W) y, p (w • y) = p y) ∧
      ∀ l y, p (u l y) = (Circle.exp (l a) : ℂ) * p y := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨(h _).mp ⟨f.val, f.property.2, fun _ => rfl⟩, fun l y => ?_⟩
    rw [sourceFreeTransform_apply, sourceFreeTransform_apply, ht]
    exact fullSourceRow_exp_of_support C hα a _ l _ f.property.1
  · rintro ⟨hp, he⟩
    obtain ⟨f, hf, hv⟩ := (h p).mpr hp
    refine ⟨⟨_, sourceFreeCut_mem C hα a outside ho hf⟩, funext fun y => ?_⟩
    refine (fullSourceRow_freeCut_of_eigen C hα a (φ y) f ?_).trans (hv y)
    intro l
    rw [← ht, hv, he, hv]

include h ho ht in
theorem multiply (f : sourceFreeComponent C hα a outside) (p : Y → ℂ)
    (hp : p ∈ sourceRelativeAlgebra C u P) (hi : ∀ (w : W) y, p (w • y) = p y) :
    ∃ g, sourceFreeTransform C hα a outside φ g = sourceFreeTransform C hα a outside φ f * p := by
  obtain ⟨⟨hf, hw⟩, he⟩ := (h.free_image a u ho ht _).mp ⟨f, rfl⟩
  refine (h.free_image a u ho ht _).mpr ⟨⟨P.mul_mem hf hp.1, ?_⟩, ?_⟩
  · exact fun w y => congrArg₂ (· * ·) (hw w y) (hi w y)
  · intro l y
    rw [Pi.mul_apply, he, hp.2, Pi.mul_apply, mul_assoc]

end SourcePaleyWiener
end Langlands.Stabilization.Ordinary.Spectral
