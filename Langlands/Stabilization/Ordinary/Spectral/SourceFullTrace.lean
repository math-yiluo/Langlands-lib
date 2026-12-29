import Langlands.Stabilization.Ordinary.Spectral.SourceHeightTwist

/-! # From compact height representatives to full spectral rows -/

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

theorem sourceClassSlice_finite (f : C.compactTests) :
    Function.HasFiniteSupport (fun q => sourceClassSlice C hα q f) := by
  apply (finite_sourceHeightClasses C f).subset
  intro q hq
  by_contra hn
  apply hq
  apply Subtype.ext
  funext x
  change sourceClassSlice C hα q f x = 0
  rw [sourceClassSlice_apply]
  by_cases hx : (ordinaryChart X.D.reductive).height x = q.out
  · have he : sourceHeightClass C x = q := by
      unfold sourceHeightClass
      rw [hx]
      exact Quotient.out_eq q
    have hz : f.val.val x = 0 := by
      by_contra h
      exact hn ⟨x, h, he⟩
    rw [hz, mul_zero]
  · simp [point, hx]

/-- Take a compact Schwartz–Bruhat slice at one lift of each height class and sum. -/
def sourceRepresentativeTest : C.compactTests →ₗ[ℂ] SchwartzBruhat (rationalPoints X.G) where
  toFun f := ∑ᶠ q, sourceClassSlice C hα q f
  map_add' f g := by
    simp only [map_add]
    exact finsum_add_distrib (sourceClassSlice_finite C hα f) (sourceClassSlice_finite C hα g)
  map_smul' a f := by
    simp only [map_smul, RingHom.id_apply]
    exact (smul_finsum' a (sourceClassSlice_finite C hα f)).symm

theorem sourceRepresentativeTest_cut (q : SourceHeightQuotient C) (f : C.compactTests) :
    sourceRepresentativeTest C hα (sourceHeightCut C hα q f) = sourceClassSlice C hα q f := by
  change (∑ᶠ r, sourceClassSlice C hα r (sourceHeightCut C hα q f)) = _
  rw [finsum_eq_single _ q, sourceClassSlice_cut, ite_eq_left rfl]
  intro r hr
  rw [sourceClassSlice_cut, ite_eq_right hr]

/-- Restrict a distribution to the sum of the representative slices. -/
def fullSourceRow : Distribution (rationalPoints X.G) →ₗ[ℂ] (C.compactTests →ₗ[ℂ] ℂ) :=
  (sourceRepresentativeTest C hα).dualMap

theorem fullSourceRow_apply (U : Distribution (rationalPoints X.G)) (f : C.compactTests) :
    fullSourceRow C hα U f = ∑ᶠ q, U (sourceClassSlice C hα q f) :=
  U.toAddMonoidHom.map_finsum (sourceClassSlice_finite C hα f)

theorem fullSourceRow_cut (U : Distribution (rationalPoints X.G)) (q : SourceHeightQuotient C) :
    (fullSourceRow C hα U).comp (sourceHeightCut C hα q) = U.comp (sourceClassSlice C hα q) := by
  ext f
  exact congrArg U (sourceRepresentativeTest_cut C hα q f)

variable (χ : Multiplicative (SourceHeightQuotient C) →* ℂˣ)

/-- Precomposition by multiplication with the unramified character pulled back from the quotient. -/
def sourceDistributionTwist : Module.End ℂ (Distribution (rationalPoints X.G)) :=
  (characterMultiplyTest (sourceHeightCharacter C χ)
    (sourceHeightCharacter_unramified C χ).isOpen_ker).dualMap

theorem fullSourceRow_twist (U : Distribution (rationalPoints X.G)) :
    fullSourceRow C hα (sourceDistributionTwist C χ U) =
      (fullSourceRow C hα U).comp (sourceHeightScale C hα (fun q => χ (Multiplicative.ofAdd q))) := by
  ext f
  rw [LinearMap.comp_apply, fullSourceRow_apply, fullSourceRow_apply]
  refine finsum_congr fun q => ?_
  rw [sourceDistributionTwist, LinearMap.dualMap_apply, sourceClassSlice_multiply,
    sourceClassSlice_scale]

theorem fullSourceRow_twist_of_support (U : Distribution (rationalPoints X.G))
    (q : SourceHeightQuotient C) (f : C.compactTests)
    (hf : ∀ x, sourceHeightClass C x ≠ q → f.val.val x = 0) :
    fullSourceRow C hα (sourceDistributionTwist C χ U) f =
      (χ (Multiplicative.ofAdd q) : ℂ) * fullSourceRow C hα U f := by
  have he : sourceHeightScale C hα (fun r => χ (Multiplicative.ofAdd r)) f =
      (χ (Multiplicative.ofAdd q) : ℂ) • f := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    rw [sourceHeightScale_apply]
    change _ = (χ (Multiplicative.ofAdd q) : ℂ) * f.val.val x
    by_cases hx : sourceHeightClass C x = q
    · rw [hx]
    · rw [hf x hx, mul_zero, mul_zero]
  rw [fullSourceRow_twist, LinearMap.comp_apply, he, map_smul, smul_eq_mul]

theorem sourceTwistStable_image (outside : Set (Distribution (rationalPoints X.G)))
    (ho : ∀ ψ : Multiplicative (SourceHeightQuotient C) →* Circle, ∀ U ∈ outside,
      sourceDistributionTwist C (Circle.toUnits.comp ψ) U ∈ Submodule.span ℂ outside) :
    SourceTwistStable C hα (fullSourceRow C hα '' outside) := by
  rintro ψ _ ⟨U, hu, rfl⟩
  have hm : fullSourceRow C hα (sourceDistributionTwist C (Circle.toUnits.comp ψ) U) ∈
      (Submodule.span ℂ outside).map (fullSourceRow C hα) := ⟨_, ho ψ U hu, rfl⟩
  rw [Submodule.map_span, fullSourceRow_twist] at hm
  exact hm

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (rationalPoints X.G) V) (hπ : IsAdmissible π)

theorem sourceDistributionTwist_character :
    sourceDistributionTwist C χ (Character.distribution X.D.dg π hπ) =
      Character.distribution X.D.dg (twist (sourceHeightCharacter C χ) π)
        ((isAdmissible_twist_iff _ _ (sourceHeightCharacter_unramified C χ).isOpen_ker).mpr hπ) := by
  rw [sourceDistributionTwist, LinearMap.dualMap_apply', ← twistedDistribution_one,
    ← twistedDistribution_one, twistedDistribution_twist_eq_comp X.D.dg π hπ 1 _
      (sourceHeightCharacter_unramified C χ).isOpen_ker]

theorem fullSourceRow_character_lift (hζ : ∀ z : C.Z, ∀ v, π z.val v = (C.ζ z : ℂ) • v)
    (s : SourceHeightQuotient C → valuationLattice X.G) (hs : ∀ q, sourceHeightProjection C (s q) = q)
    (f : C.compactTests) :
    fullSourceRow C hα (Character.distribution X.D.dg π hπ) f =
      ∑ᶠ q, Character.distribution X.D.dg π hπ
        ((ordinaryChart X.D.reductive).slice (s q) (ordinaryTestEquiv X.D.reductive hα f.val)) := by
  rw [fullSourceRow_apply]
  exact finsum_congr fun q => sourceHeightTrace_lift C hα q π hπ hζ (s q) (hs q) f

end Langlands.Stabilization.Ordinary.Spectral
