import Langlands.TraceFormula.Ordinary.NormOneTest
import Langlands.Global.AdelicArchimedeanKernelLift

/-! # Archimedean operators on ordinary adelic Hecke tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj Classical ENNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.Ordinary.TestCompacts

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  (D : TestCompacts F G)

local notation "A" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "B" => FiniteAdelicGroupPoints F G
local notation "sl" => functionInfiniteSlice F G
local notation "Op" => (M → ℂ) →ₗ[ℂ] (M → ℂ)

/-- The archimedean part of the ordinary Hecke bound. -/
structure ArchAt (b : D.ordinary.Bound) (p : M → ℂ) : Prop where
  cont : Continuous p
  smooth : p ∈ InfinitePlotSmoothFunctions F G
  compact : HasCompactSupport p
  left : ∀ a : M, (fun k : D.K => p (k.val⁻¹ * a)) ∈ b.coeff
  right : ∀ a : M, (fun k : D.K => p (a * k.val)) ∈ b.coeff

/-- Local hypothesis on the operator. Its values outside the test space are unused. -/
def PreservesArch (T : Op) : Prop := ∀ b p, D.ArchAt b p → D.ArchAt b (T p)

private theorem slice_continuous (f : A → ℂ) (hf : Continuous f) (y : B) :
    Continuous (sl f y) := by
  have h : Continuous (fun a : M => pair F G a y) := by
    have hp : Continuous (fun a : M => (a, y)) := Continuous.prodMk_left y
    change Continuous ((fun p : M × B => pair F G p.1 p.2) ∘ fun a => (a, y))
    exact (continuous_pair F G).comp hp
  exact hf.comp h

private theorem slice_compact (f : A → ℂ) (hf : HasCompactSupport f) (y : B) :
    HasCompactSupport (sl f y) := by
  have hs : IsCompact (infinite F G '' tsupport f) :=
    (show IsCompact (tsupport f) from hf).image (infinite F G).continuous
  apply HasCompactSupport.of_support_subset_isCompact hs
  intro a ha
  exact ⟨pair F G a y, subset_tsupport f ha, infinite_pair F G a y⟩

private theorem slice_left_rows {b : D.ordinary.Bound} (f : A → ℂ)
    (h : D.ordinary.HasBound b f) (y : B) (a : M) :
    (fun k : D.K => sl f y (k.val⁻¹ * a)) ∈ b.coeff := by
  have he (k : D.K) : (ofInfinite F G k.val)⁻¹ * pair F G a y = pair F G (k.val⁻¹ * a) y := by
    rw [← map_inv, ofInfinite_eq_pair, AdelicGroupPoints.pair_mul, one_mul]
  have hleft : (fun k : D.K => f ((ofInfinite F G k.val)⁻¹ * pair F G a y)) ∈ b.coeff :=
    h.1 (pair F G a y)
  simpa only [he, functionInfiniteSlice] using hleft

private theorem slice_right_rows {b : D.ordinary.Bound} (f : A → ℂ)
    (h : D.ordinary.HasBound b f) (y : B) (a : M) :
    (fun k : D.K => sl f y (a * k.val)) ∈ b.coeff := by
  have he (k : D.K) : pair F G a y * ofInfinite F G k.val = pair F G (a * k.val) y := by
    rw [ofInfinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one]
  have hright : (fun k : D.K => f (pair F G a y * ofInfinite F G k.val)) ∈ b.coeff :=
    h.2.1 (pair F G a y)
  simpa only [he, functionInfiniteSlice] using hright

theorem archAt_slice {b : D.ordinary.Bound} (f : D.ordinary.space)
    (h : D.ordinary.HasBound b f.val) (y : B) : D.ArchAt b (sl f.val y) :=
  ⟨slice_continuous f.val (D.isTest f).1.1 y, (D.isTest f).1.2.1 y,
    slice_compact f.val (D.isTest f).2.1 y, D.slice_left_rows f.val h y,
    D.slice_right_rows f.val h y⟩

/-- Act on the infinite slice at each fixed finite point. -/
def applyArch (T : Op) (f : A → ℂ) (x : A) : ℂ :=
  T (sl f (finite F G x)) (infinite F G x)

theorem slice_applyArch (T : Op) (f : A → ℂ) (y : B) :
    sl (applyArch T f) y = T (sl f y) := by
  funext a
  simp [applyArch, functionInfiniteSlice]

private theorem slice_right {b : D.ordinary.Bound} {f : A → ℂ}
    (h : D.ordinary.HasBound b f) (y l : B) (hl : l ∈ b.level) :
    sl f (y * l) = sl f y := by
  funext a
  have he : f (pair F G a y * ofFinite F G l) = f (pair F G a y) := h.2.2.2 l hl _
  simpa only [ofFinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one, functionInfiniteSlice] using he

private theorem slice_left {b : D.ordinary.Bound} {f : A → ℂ}
    (h : D.ordinary.HasBound b f) (l y : B) (hl : l ∈ b.level) :
    sl f (l * y) = sl f y := by
  funext a
  have he := h.2.2.1 l hl (pair F G a y)
  simpa only [ofFinite_eq_pair, AdelicGroupPoints.pair_mul, one_mul, functionInfiniteSlice] using he

theorem slice_locallyConstant {b : D.ordinary.Bound} {f : A → ℂ}
    (h : D.ordinary.HasBound b f) : IsLocallyConstant (sl f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  have hL : ∀ᶠ l in 𝓝 y, y⁻¹ * l ∈ b.level :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (b.level.isOpen.mem_nhds (by simp))
  filter_upwards [hL] with l hl
  simpa only [mul_inv_cancel_left] using D.slice_right h y (y⁻¹ * l) hl

variable {D}

theorem PreservesArch.hasBound {T : Op} (hT : D.PreservesArch T) {b : D.ordinary.Bound}
    (f : D.ordinary.space) (h : D.ordinary.HasBound b f.val) :
    D.ordinary.HasBound b (applyArch T f.val) := by
  have hp (y : B) := hT b _ (D.archAt_slice f h y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    change (fun k : D.K => applyArch T f.val ((ofInfinite F G k.val)⁻¹ * x)) ∈ b.coeff
    simpa only [applyArch, map_mul, map_inv, finite_ofInfinite, infinite_ofInfinite,
      inv_one, one_mul] using (hp (finite F G x)).left (infinite F G x)
  · intro x
    change (fun k : D.K => applyArch T f.val (x * ofInfinite F G k.val)) ∈ b.coeff
    simpa only [applyArch, map_mul, finite_ofInfinite, infinite_ofInfinite,
      mul_one] using (hp (finite F G x)).right (infinite F G x)
  · intro l hl x
    simp only [applyArch, map_mul, finite_ofFinite, infinite_ofFinite,
      one_mul, D.slice_left h l _ hl]
  · intro l hl x
    change applyArch T f.val (x * ofFinite F G l) = _
    simp only [applyArch, map_mul, finite_ofFinite, infinite_ofFinite,
      mul_one, D.slice_right h _ l hl]

theorem PreservesArch.compact {T : Op} (hT : D.PreservesArch T) (f : D.ordinary.space) :
    HasCompactSupport (applyArch T f.val) := by
  obtain ⟨b, h⟩ := f.property.2.2.2
  let K := finite F G '' tsupport f.val
  have hK : IsCompact K := (show IsCompact (tsupport f.val) from (D.isTest f).2.1).image
    (finite F G).continuous
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S := Set.range (fun y : K => sl f.val y.val)
  have hs : S.Finite := ((D.slice_locallyConstant h).comp_continuous
    (continuous_subtype_val (p := fun x => x ∈ K))).range_finite
  have hu : IsCompact (⋃ p ∈ S, tsupport (T p)) := by
    apply hs.isCompact_biUnion
    rintro _ ⟨y, rfl⟩
    exact (hT b _ (D.archAt_slice f h y.val)).compact
  apply HasCompactSupport.of_support_subset_isCompact
    ((split F G).toHomeomorph.isCompact_preimage.mpr (hu.prod hK))
  intro x hx
  have hmem : finite F G x ∈ K := by
    by_contra hn
    have hz : sl f.val (finite F G x) = 0 := by
      funext a
      by_contra ha
      exact hn ⟨pair F G a (finite F G x), subset_tsupport _ ha, finite_pair F G a _⟩
    exact hx (by simp only [applyArch, hz, map_zero, Pi.zero_apply])
  exact ⟨Set.mem_biUnion ⟨⟨finite F G x, hmem⟩, rfl⟩ (subset_tsupport _ hx), hmem⟩

theorem PreservesArch.mem {T : Op} (hT : D.PreservesArch T) (f : D.ordinary.space) :
    applyArch T f.val ∈ D.ordinary.space := by
  obtain ⟨b, h⟩ := f.property.2.2.2
  have hp (y : B) := hT b _ (D.archAt_slice f h y)
  have hb := hT.hasBound f h
  refine ⟨⟨?_, ?_, b.level.toSubgroup, b.level.isOpen, hb.2.2.2⟩,
    ⟨_, hT.compact f, ?_⟩, ?_, b, hb⟩
  · rw [continuous_iff_continuousAt]
    intro x
    refine (((hp (finite F G x)).cont.comp (infinite F G).continuous).continuousAt).congr ?_
    filter_upwards [((finite F G).continuous.continuousAt (x := x)).eventually
      ((D.slice_locallyConstant h).eventually_eq _)] with y hy
    exact congrArg (fun p : M → ℂ => T p (infinite F G y)) hy.symm
  · intro y
    rw [slice_applyArch]
    exact (hp y).smooth
  · intro x hx
    exact ⟨x, subset_tsupport _ hx, 1, mul_one _⟩
  · intro x z
    have hz : z.val = 1 := z.property
    change _ = _ * (((1 : D.ordinary.X →ₜ* ℂˣ) z)⁻¹ : ℂˣ).val
    simp [hz]

/-- The induced endomorphism of ordinary adelic Hecke tests. -/
def PreservesArch.action {T : Op} (hT : D.PreservesArch T) : Module.End ℂ D.ordinary.space where
  toFun f := ⟨_, hT.mem f⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    exact congrArg (fun p : M → ℂ => p (infinite F G x))
      (T.map_add (sl f.val (finite F G x)) (sl g.val (finite F G x)))
  map_smul' c f := by
    apply Subtype.ext
    funext x
    exact congrArg (fun p : M → ℂ => p (infinite F G x))
      (T.map_smul c (sl f.val (finite F G x)))

theorem PreservesArch.action_slice {T : Op} (hT : D.PreservesArch T) (f : D.ordinary.space) (y : B) :
    sl (hT.action f).val y = T (sl f.val y) := slice_applyArch T f.val y

section Integration

variable [LocallyOfFiniteType G.X.hom] {H : Type*} [NormedAddCommGroup H]
  [NormedSpace ℂ H]

local instance finitePointsMeasurableSpace : MeasurableSpace B := borel B
local instance finitePointsBorelSpace : BorelSpace B := ⟨rfl⟩
local notation "dm" => (Measure.haar : Measure M)
local notation "db" => (Measure.haar : Measure B)

private theorem split_integral (f : D.ordinary.space) (φ : A → H) (hc : Continuous φ) :
    (∫ x, f.val x • φ x ∂(((dm).prod db).map (split F G).symm)) =
      ∫ y, ∫ a, sl f.val y a • φ (pair F G a y) ∂dm ∂db := by
  let e := (split F G).symm.toHomeomorph
  let p (z : M × B) := f.val (e z) • φ (e z)
  have hp : Continuous p := ((D.isTest f).1.1.comp e.continuous).smul (hc.comp e.continuous)
  have hs : HasCompactSupport p :=
    ((D.isTest f).2.1.comp_homeomorph e).smul_right
  change (∫ x, f.val x • φ x ∂(((dm).prod db).map e.toMeasurableEquiv)) = _
  rw [integral_map_equiv]
  exact integral_prod_symm p (hp.integrable_of_hasCompactSupport hs)

/-- A simultaneous archimedean scalar identity on vectors implies the same
identity for the full adelic integrated operator, for any Haar normalization. -/
theorem PreservesArch.integral {T : Op} (hT : D.PreservesArch T)
    (mA : Measure A) [mA.IsHaarMeasure] (π : Representation ℂ A H)
    (hc : ∀ u, Continuous (fun x => π x u)) (c : ℂ)
    (hlocal : ∀ b p, D.ArchAt b p → ∀ u : H,
      (∫ a, T p a • π (ofInfinite F G a) u ∂dm) =
        c • ∫ a, p a • π (ofInfinite F G a) u ∂dm)
    (f : D.ordinary.space) (u : H) :
    (∫ x, (hT.action f).val x • π x u ∂mA) = c • ∫ x, f.val x • π x u ∂mA := by
  let ν := ((dm).prod db).map (split F G).symm
  have : ν.IsHaarMeasure := (split F G).symm.isHaarMeasure_map _
  have hmA : mA = (Measure.haarScalarFactor mA ν : ℝ≥0∞) • ν :=
    Measure.isMulLeftInvariant_eq_smul mA ν
  rw [hmA, integral_smul_measure, integral_smul_measure, smul_comm c]
  congr 1
  rw [split_integral _ _ (hc u), split_integral _ _ (hc u), ← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  have he (a : M) : π (pair F G a y) u = π (ofInfinite F G a) (π (ofFinite F G y) u) := by
    rw [← Module.End.mul_apply, ← map_mul, ofInfinite_eq_pair, ofFinite_eq_pair,
      AdelicGroupPoints.pair_mul, mul_one, one_mul]
  obtain ⟨b, hb⟩ := f.property.2.2.2
  simp only [hT.action_slice, he]
  exact hlocal b _ (D.archAt_slice f hb y) _

end Integration

end Langlands.TraceFormula.Ordinary.TestCompacts
