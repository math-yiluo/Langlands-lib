import Langlands.Stabilization.Ordinary.Spectral.SourceOrbitTranslation
import Langlands.Stabilization.Ordinary.Spectral.SourceTraceDecay
import Langlands.BaseChange.TwistedCharacter.TwistRegularity
import Langlands.Representation.Twist.AdmissibilityProof

/-! # Traces of admissible representations on a single source height class -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2200000

open CategoryTheory MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy.GeometricTransfer
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)

abbrev SourceHeightQuotient :=
  valuationLattice X.G ⧸ centralPeriods (sourceCentralChart X) (sourcePeriodGroup C)

abbrev sourceHeightProjection : valuationLattice X.G →+ SourceHeightQuotient C :=
  QuotientAddGroup.mk' _

theorem sourceHeightProjection_spec :
    IsHeightProjection (ordinaryChart X.D.reductive) C.Z (sourceHeightProjection C) := by
  intro x y
  refine (isHeightProjection_mk (sourceCentralChart X) (sourcePeriodGroup C) x y).trans ?_
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨⟨z.val.val, z.property⟩, hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨⟨C.pointOf z, z.property⟩, hz⟩

/-- Pull back a character of the valuation quotient to the local group. -/
def sourceHeightCharacter (χ : Multiplicative (SourceHeightQuotient C) →* ℂˣ) :
    rationalPoints X.G →* ℂˣ where
  toFun x := χ (Multiplicative.ofAdd
    (sourceHeightProjection C ((ordinaryChart X.D.reductive).linear (Additive.ofMul x))))
  map_one' := by rw [ofMul_one, map_zero, map_zero, ofAdd_zero, map_one]
  map_mul' x y := by rw [ofMul_mul, map_add, map_add, ofAdd_add, map_mul]

variable (χ : Multiplicative (SourceHeightQuotient C) →* ℂˣ)

theorem sourceHeightCharacter_apply (x : rationalPoints X.G) :
    sourceHeightCharacter C χ x = χ (Multiplicative.ofAdd (sourceHeightClass C x)) := by
  let l := (ordinaryChart X.D.reductive).linear (Additive.ofMul x)
  change χ (Multiplicative.ofAdd (sourceHeightProjection C l)) =
    χ (Multiplicative.ofAdd (sourceHeightProjection C (0 + l)))
  rw [zero_add]

theorem sourceHeightCharacter_period (z : C.Z) : sourceHeightCharacter C χ z.val = 1 := by
  let D := ordinaryChart X.D.reductive
  have he : sourceHeightProjection C (D.linear (Additive.ofMul z.val)) = 0 := by
    rw [← map_zero (sourceHeightProjection C)]
    exact ((sourceHeightProjection_spec C _ _).mpr ⟨z, zero_add _⟩).symm
  change χ (Multiplicative.ofAdd (sourceHeightProjection C (D.linear (Additive.ofMul z.val)))) = 1
  rw [he, ofAdd_zero, map_one]

theorem sourceHeightCharacter_unramified : IsUnramifiedCharacter (sourceHeightCharacter C χ) := by
  intro K hK k hk
  let D : HeightChart K ℤ := ⟨0, 0, IsLocallyConstant.const 0⟩
  let L := subgroupHeight (ordinaryChart X.D.reductive) K
  have hc : IsCompact (D.kernel : Set K) := by
    rw [Subtype.isCompact_iff]
    convert hK using 1
    ext x
    exact ⟨fun ⟨y, _, he⟩ => he ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl, rfl⟩⟩
  have he : (ordinaryChart X.D.reductive).linear (Additive.ofMul k) = 0 :=
    zero_on_compact_height_kernel D L hc ⟨k, hk⟩ rfl
  change χ (Multiplicative.ofAdd (sourceHeightProjection C
    ((ordinaryChart X.D.reductive).linear (Additive.ofMul k)))) = 1
  rw [he, map_zero, ofAdd_zero, map_one]

variable (hα : X.α = Iso.refl X.G) (q : SourceHeightQuotient C)

/-- Compact test at a chosen lift of a valuation class. -/
def sourceClassSlice : C.compactTests →ₗ[ℂ] SchwartzBruhat (rationalPoints X.G) :=
  ((ordinaryChart X.D.reductive).slice q.out).comp
    ((ordinaryTestEquiv X.D.reductive hα).toLinearMap.comp C.compactTests.subtype)

theorem sourceClassSlice_apply (f : C.compactTests) (x : rationalPoints X.G) :
    sourceClassSlice C hα q f x =
      point q.out ((ordinaryChart X.D.reductive).height x) * f.val.val x := rfl

theorem sourceClassSlice_pull (k : centralPoints X.G) (hk : k ∈ (sourceCentralChart X).kernel)
    (f : C.compactTests) : sourceClassSlice C hα q (sourcePull C k f) =
      TestFunction.leftTranslate k.val⁻¹ (sourceClassSlice C hα q f) := by
  apply Subtype.ext
  funext x
  change sourceClassSlice C hα q (sourcePull C k f) x =
    sourceClassSlice C hα q f ((k.val⁻¹)⁻¹ * x)
  change (ordinaryChart X.D.reductive).linear (Additive.ofMul k.val) = 0 at hk
  rw [inv_inv, sourceClassSlice_apply, sourceClassSlice_apply, height_mul_left, hk, add_zero,
    sourcePull_apply]

theorem sourceClassSlice_multiply (f : C.compactTests) :
    characterMultiplyTest (sourceHeightCharacter C χ) (sourceHeightCharacter_unramified C χ).isOpen_ker
      (sourceClassSlice C hα q f) = (χ (Multiplicative.ofAdd q) : ℂ) • sourceClassSlice C hα q f := by
  apply Subtype.ext
  funext x
  change (sourceHeightCharacter C χ x : ℂ) * sourceClassSlice C hα q f x =
    (χ (Multiplicative.ofAdd q) : ℂ) * sourceClassSlice C hα q f x
  rw [sourceHeightCharacter_apply, sourceClassSlice_apply]
  by_cases h : (ordinaryChart X.D.reductive).height x = q.out
  · have hx : sourceHeightClass C x = q := by
      unfold sourceHeightClass
      rw [h]
      exact Quotient.out_eq q
    rw [hx]
  · simp [point, h]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (rationalPoints X.G) V) (hπ : IsAdmissible π)

/-- Admissible trace on the chosen lift. -/
def sourceHeightTrace : C.compactTests →ₗ[ℂ] ℂ :=
  (Character.distribution X.D.dg π hπ).comp (sourceClassSlice C hα q)

theorem sourceHeightTrace_lift (hζ : ∀ z : C.Z, ∀ v, π z.val v = (C.ζ z : ℂ) • v)
    (l : valuationLattice X.G) (hl : sourceHeightProjection C l = q) (f : C.compactTests) :
    sourceHeightTrace C hα q π hπ f = Character.distribution X.D.dg π hπ
      ((ordinaryChart X.D.reductive).slice l (ordinaryTestEquiv X.D.reductive hα f.val)) := by
  let g : centralAc (ordinaryChart X.D.reductive) C.Z C.ζ :=
    ⟨ordinaryTestEquiv X.D.reductive hα f.val, mem_centralAc.mpr (mem_centralCompact.mp f.property).1⟩
  have ho : sourceHeightProjection C q.out = q := Quotient.out_eq q
  exact slice_eq_of_projection (sourceHeightProjection_spec C)
    (distribution_translate X.D.dg π hπ hζ) g (ho.trans hl.symm)

theorem sourceHeightTrace_pull (k : centralPoints X.G) (hk : k ∈ (sourceCentralChart X).kernel)
    {c : ℂ} (hc : ∀ v, π k.val⁻¹ v = c • v) (f : C.compactTests) :
    sourceHeightTrace C hα q π hπ (sourcePull C k f) = c * sourceHeightTrace C hα q π hπ f := by
  simp only [sourceHeightTrace, LinearMap.comp_apply, sourceClassSlice_pull C hα q k hk,
    ← twistedDistribution_one, twistedDistribution_apply]
  rw [← smul_eq_mul, ← map_smul]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  ext v
  change integratedAction X.D.dg π hπ.1 (TestFunction.leftTranslate k.val⁻¹
    (sourceClassSlice C hα q f)) v = c • integratedAction X.D.dg π hπ.1 (sourceClassSlice C hα q f) v
  rw [integratedAction_leftTranslate, hc]

theorem sourceHeightCharacter_twist_period (hζ : ∀ z : C.Z, ∀ v, π z.val v = (C.ζ z : ℂ) • v)
    (z : C.Z) (v : V) : twist (sourceHeightCharacter C χ) π z.val v = (C.ζ z : ℂ) • v := by
  change (sourceHeightCharacter C χ z.val : ℂ) • π z.val v = _
  rw [sourceHeightCharacter_period, Units.val_one, one_smul, hζ]

theorem sourceHeightTrace_twist :
    sourceHeightTrace C hα q (twist (sourceHeightCharacter C χ) π)
      ((isAdmissible_twist_iff _ _ (sourceHeightCharacter_unramified C χ).isOpen_ker).mpr hπ) =
    (χ (Multiplicative.ofAdd q) : ℂ) • sourceHeightTrace C hα q π hπ := by
  ext f
  simp only [sourceHeightTrace, LinearMap.smul_apply, LinearMap.comp_apply, ← twistedDistribution_one]
  rw [twistedDistribution_twist_eq_comp X.D.dg π hπ 1 _
    (sourceHeightCharacter_unramified C χ).isOpen_ker, LinearMap.comp_apply,
    sourceClassSlice_multiply, map_smul]

end Langlands.Stabilization.Ordinary.Spectral
