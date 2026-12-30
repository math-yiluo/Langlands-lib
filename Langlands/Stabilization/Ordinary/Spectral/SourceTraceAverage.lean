import Langlands.Stabilization.Ordinary.Spectral.SourceFreeMultiplier
import Langlands.Stabilization.Ordinary.Spectral.CentralOrbitalProjection

/-! # Normalized central averaging and the full source trace -/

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
universe v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G)

theorem sourceCentre_closed : IsClosed (C.Z : Set (rationalPoints X.G)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  let D := twistedHeight X.α
  let b := D.linear (Additive.ofMul x)
  let S := (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}
  have ho : IsOpen S := (D.loc.isClopen_fiber b).isOpen
  refine ⟨S ∩ ((C.Z : Set _) ∩ S)ᶜ, ?_, ho.inter (C.compact b).isClosed.isOpen_compl,
    rfl, fun h => hx h.1⟩
  exact fun g hg h => hg.2 ⟨h, hg.1⟩

theorem sourceCentre_central : C.Z ≤ Subgroup.center (rationalPoints X.G) :=
  C.central.trans (rationalCenterComparison F X.G X.D.reductive).le

local instance sourceCentreNormal : C.Z.Normal :=
  Subgroup.normal_of_le_center (sourceCentre_central C)

variable (dz : Measure C.Z) [dz.IsHaarMeasure]

/-- Central averaging divided by the volume of the central height kernel. -/
def normalizedSourceAverage : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] C.compactTests :=
  (dz.real (shiftFibre (ordinaryChart X.D.reductive) C.Z 0 0) : ℂ)⁻¹ •
    centralCompactAverage (twistedHeight X.α) ⟨C.ζ, C.smooth⟩ dz (sourceCentre_closed C)
      (sourceCentre_central C) C.compact

variable (U : Distribution (rationalPoints X.G))
  (hU : ∀ (z : C.Z) g, U (TestFunction.leftTranslate z.val g) = (C.ζ z : ℂ) * U g)

include hU in
theorem fullSourceRow_average_cut (b : valuationLattice X.G)
    (f : SchwartzBruhat (rationalPoints X.G)) :
    fullSourceRow C hα U (normalizedSourceAverage C dz
      ((ordinaryChart X.D.reductive).compactCut (point b) f)) =
      U ((ordinaryChart X.D.reductive).compactCut (point b) f) := by
  let D := ordinaryChart X.D.reductive
  let ω : SmoothUnitaryCharacter C.Z := ⟨C.ζ, C.smooth⟩
  have hc := sourceCentre_central C
  have hZ := sourceCentre_closed C
  have hD := compact_central_valuation_fibre X.D.reductive hZ hc
  let m := dz.real (shiftFibre D C.Z 0 0)
  have hm : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (shiftFibre_mass_pos dz hD).ne'
  let g := D.compactCut (point b) f
  let A := centralCompactAverage (twistedHeight X.α) ω dz hZ hc C.compact
  have he (q : SourceHeightQuotient C) : U (sourceClassSlice C hα q (A g)) =
      m • ({y | q = sourceHeightProjection C y}.indicator (fun y => U (D.compactCut (point y) f)) b) := by
    have eq : sourceHeightProjection C q.out = q := Quotient.out_eq q
    have h := distribution_centralAverage_cut D ω dz hZ hc hD (sourceHeightProjection_spec C)
      q.out b f U hU
    rw [eq] at h
    exact h
  change fullSourceRow C hα U ((m : ℂ)⁻¹ • A g) = U g
  rw [map_smul, fullSourceRow_apply, finsum_eq_single _ (sourceHeightProjection C b), he,
    Set.indicator_of_mem (show b ∈ {y | sourceHeightProjection C b = sourceHeightProjection C y} from rfl),
    Complex.real_smul, smul_eq_mul, inv_mul_cancel_left₀ hm]
  intro q hq
  rw [he, Set.indicator_of_notMem (show b ∉ {y | q = sourceHeightProjection C y} from hq),
    smul_zero]

include hU in
theorem fullSourceRow_average (f : SchwartzBruhat (rationalPoints X.G)) :
    fullSourceRow C hα U (normalizedSourceAverage C dz f) = U f := by
  let D := ordinaryChart X.D.reductive
  let A := finite_height_image D (TestFunction.isCompact_support f)
  let T (b : valuationLattice X.G) := D.compactCut (point b) f
  have hfin (g : rationalPoints X.G) (hg : f g ≠ 0) : D.height g ∈ A.toFinset :=
    A.mem_toFinset.mpr ⟨g, hg, rfl⟩
  have hsum : f = ∑ b ∈ A.toFinset, T b := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    funext g
    rw [Finset.sum_apply]
    change f g = ∑ b ∈ A.toFinset, point b (D.height g) * f g
    by_cases hg : f g = 0
    · simp [hg]
    rw [Finset.sum_eq_single_of_mem _ (hfin g hg)]
    · simp [point]
    · intro b _ hb
      simp [point, Ne.symm hb]
  rw [hsum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun b _ => fullSourceRow_average_cut C hα dz U hU b f

theorem sourceCharacterSpan_translate {ω : centralPoints X.G → ℂ}
    {V : Distribution (rationalPoints X.G)} (hV : V ∈ sourceCharacterSpan.{v} C ω)
    (z : C.Z) (g : SchwartzBruhat (rationalPoints X.G)) :
    V (TestFunction.leftTranslate z.val g) = (C.ζ z : ℂ) * V g := by
  induction hV using Submodule.span_induction with
  | mem u h =>
    obtain ⟨W, _, _, π, hπ, hζ, _, rfl⟩ := h
    exact distribution_translate X.D.dg π hπ hζ z g
  | zero => simp
  | add a b _ _ ha hb => rw [LinearMap.add_apply, LinearMap.add_apply, ha, hb, mul_add]
  | smul a b _ hb =>
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hb, smul_eq_mul, smul_eq_mul, mul_left_comm]

variable {Y : Type*} (outside : Set (Distribution (rationalPoints X.G)))
  (φ : Y → Distribution (rationalPoints X.G))

/-- Realization of a transform with prescribed vanishing is unchanged on passing
from compact tests to tests compact modulo the centre. -/
theorem fullSourceRow_realize_iff
    (ho : ∀ V ∈ outside, ∀ (z : C.Z) g,
      V (TestFunction.leftTranslate z.val g) = (C.ζ z : ℂ) * V g)
    (hi : ∀ y (z : C.Z) g,
      φ y (TestFunction.leftTranslate z.val g) = (C.ζ z : ℂ) * φ y g)
    (p : Y → ℂ) :
    (∃ f ∈ sourceSpectralTests C (fullSourceRow C hα '' outside),
      ∀ y, fullSourceRow C hα (φ y) f = p y) ↔
    ∃ g : SchwartzBruhat (rationalPoints X.G), (∀ V ∈ outside, V g = 0) ∧
      ∀ y, φ y g = p y := by
  constructor
  · rintro ⟨f, hf, hp⟩
    exact ⟨sourceRepresentativeTest C hα f,
      fun V hv => (mem_sourceSpectralTests C).mp hf _ ⟨V, hv, rfl⟩, hp⟩
  · rintro ⟨g, hg, hp⟩
    let : LocallyCompactSpace C.Z := (sourceCentre_closed C).locallyCompactSpace
    refine ⟨normalizedSourceAverage C Measure.haar g, (mem_sourceSpectralTests C).mpr ?_,
      fun y => (fullSourceRow_average C hα Measure.haar (φ y) (hi y) g).trans (hp y)⟩
    rintro _ ⟨V, hv, rfl⟩
    exact (fullSourceRow_average C hα Measure.haar V (ho V hv) g).trans (hg V hv)

theorem sourcePaleyWiener_iff_compact {Y : Type}
    (ψ : Y → Distribution (rationalPoints X.G)) (P : Subalgebra ℂ (Y → ℂ))
    (W : Type) [Group W] [MulAction W Y]
    (ho : ∀ V ∈ outside, ∃ ω, V ∈ sourceCharacterSpan.{v} C ω)
    (hi : ∀ y, ∃ ω, ψ y ∈ sourceCharacterSpan.{v} C ω) :
    SourcePaleyWiener C hα outside ψ P W ↔
    ∀ p : Y → ℂ, (∃ g : SchwartzBruhat (rationalPoints X.G),
      (∀ V ∈ outside, V g = 0) ∧ ∀ y, ψ y g = p y) ↔
      p ∈ P ∧ ∀ (w : W) y, p (w • y) = p y := by
  unfold SourcePaleyWiener
  refine forall_congr' fun p => iff_congr (fullSourceRow_realize_iff C hα outside ψ ?_ ?_ p) Iff.rfl
  · intro V hv
    obtain ⟨_, h⟩ := ho V hv
    exact sourceCharacterSpan_translate C h
  · intro y
    obtain ⟨_, h⟩ := hi y
    exact sourceCharacterSpan_translate C h

end Langlands.Stabilization.Ordinary.Spectral
