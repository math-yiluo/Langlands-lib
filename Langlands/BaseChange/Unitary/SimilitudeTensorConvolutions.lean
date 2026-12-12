import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.Analysis.Local.CompactQuotientSmoothTraceClassReduction

/-! # Convolution and trace class for the adelic tensor tests -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Hecke Langlands.TraceFormula
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.BaseChange.Unitary

variable (k : Type) [Field k] [NumberField k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints k G
local notation "A∞" => InfiniteAdelicGroupPoints k G
local notation "Af" => FiniteAdelicGroupPoints k G
local notation "T" => Gm (Spec (CommRingCat.of k))

private local instance : MeasurableSpace A∞ := borel _
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace A∞ := ⟨rfl⟩
private local instance : BorelSpace Af := ⟨rfl⟩

private def compactTensor (a : C_c(A∞, ℂ)) (b : C_c(Af, ℂ)) : C_c(A, ℂ) := by
  refine ⟨⟨fun x => a (infinite k G x) * b (finite k G x), ?_⟩, ?_⟩
  · exact (a.continuous.comp (infinite k G).continuous).mul
      (b.continuous.comp (finite k G).continuous)
  · apply HasCompactSupport.intro
      ((a.hasCompactSupport.prod b.hasCompactSupport).image (split k G).symm.continuous)
    intro x hx
    by_contra hn
    have ha := subset_tsupport a (left_ne_zero_of_mul hn)
    have hb := subset_tsupport b (right_ne_zero_of_mul hn)
    exact hx ⟨split k G x, ⟨ha, hb⟩, (split k G).symm_apply_apply x⟩

set_option maxHeartbeats 1400000 in
/-- The compact-open level indicator extends each archimedean convolution
summand to a convolution on the full adelic group. -/
theorem SimilitudeTensorTest.finiteConvolutionSum
    {S : Finset (Langlands.Global.FinitePlace k)} {U : SimilitudeTensorLevel k G S}
    (f : SimilitudeTensorTest k G U) : SimilitudeFiniteConvolutionSum k G f.global := by
  classical
  let V := fun v => (U.level v).toSubgroup
  let K := finiteTensorTail k G (∅ : Finset (Langlands.Global.FinitePlace k)) V
  let Kaway := finiteTensorTail k G S V
  have hKopen : IsOpen (K : Set Af) := by
    convert U.openProduct using 1
    ext x
    exact ⟨fun hx v => hx v (Finset.notMem_empty v), fun hx v _ => hx v⟩
  have hKawayOpen : IsOpen (Kaway : Set Af) :=
    Subgroup.isOpen_mono (H₁ := K) (H₂ := Kaway)
      (fun x hx v _ => hx v (Finset.notMem_empty v)) hKopen
  have hKaway : IsClopen (Kaway : Set Af) :=
    ⟨Subgroup.isClosed_of_isOpen Kaway hKawayOpen, hKawayOpen⟩
  let b₀ := finiteSchwartzTensor k G S V hKaway U.compactProduct f.atFinite
  let b : C_c(Af, ℂ) :=
    ⟨⟨b₀, b₀.locallyConstant.continuous⟩, b₀.hasCompactSupport⟩
  have hf (x : A) : f.global x = f.arch (infinite k G x) * b (finite k G x) := by
    rw [f.tensor]
    congr 1
    exact (finiteSchwartzTensor_apply_finite k G S V hKaway U.compactProduct f.atFinite x).symm
  obtain ⟨hJ, hb⟩ := adelicFiniteSchwartzTensor k G S V hKaway U.compactProduct U.level
    (fun v _ => U.compactLevel v)
  let J := finiteSchwartzTensorLevel k G S V hKaway U.level
  have hb' : b₀ ∈ TestFunction.biInvariant J.toSubgroup J.toSubgroup := hb f.atFinite
    (fun v _ => ⟨fun y x => by simpa only [OneMemClass.coe_one, mul_one] using f.biLevel v y 1 x,
      fun y x => by simpa only [OneMemClass.coe_one, one_mul] using f.biLevel v 1 y x⟩)
  let mInf := U.infiniteMeasure
  let mFin := U.finiteMeasure
  let : mFin.IsHaarMeasure := U.finiteHaar
  let : mInf.IsHaarMeasure := U.infiniteHaar
  let : SigmaFinite mFin := by infer_instance
  let : SigmaFinite mInf := by infer_instance
  let c : ℂ := (mFin (J : Set Af)).toReal
  have hc : c ≠ 0 := by
    have hpos : mFin (J : Set Af) ≠ 0 := J.isOpen.measure_ne_zero mFin ⟨1, J.one_mem⟩
    have hfin : mFin (J : Set Af) ≠ ⊤ := hJ.measure_lt_top.ne
    change ((mFin (J : Set Af)).toReal : ℂ) ≠ 0
    exact_mod_cast ENNReal.toReal_ne_zero.mpr ⟨hpos, hfin⟩
  let e : C_c(Af, ℂ) := by
    let e₀ := LocallyConstant.indicator (LocallyConstant.const Af c⁻¹) ⟨J.isClosed, J.isOpen⟩
    refine ⟨⟨e₀, e₀.continuous⟩, HasCompactSupport.intro hJ ?_⟩
    intro x hx
    exact Set.indicator_of_notMem hx _
  have heval (y : Af) : e y = (J : Set Af).indicator (fun _ => c⁻¹) y := rfl
  have he (x : Af) : (∫ y, e y * b (y⁻¹ * x) ∂mFin) = b x := by
    calc
      _ = ∫ y in (J : Set Af), c⁻¹ * b x ∂mFin := by
        rw [← integral_indicator J.isOpen.measurableSet]
        apply integral_congr_ae
        filter_upwards with y
        by_cases hy : y ∈ J
        · rw [Set.indicator_of_mem hy, heval, Set.indicator_of_mem hy]
          congr 1
          exact hb'.1 (⟨y⁻¹, J.inv_mem hy⟩ : J.toSubgroup) x
        · rw [Set.indicator_of_notMem hy, heval, Set.indicator_of_notMem hy, zero_mul]
      _ = b x := by
        rw [setIntegral_const]
        change c * (c⁻¹ * b x) = _
        rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  obtain ⟨m, a, a', ha⟩ := f.archConvolutions
  refine ⟨m, fun s => compactTensor k G (a s) e, fun s => compactTensor k G (a' s) b, ?_⟩
  intro x
  rw [hf, ha, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [← he (finite k G x), ← integral_prod_mul]
  let F : A∞ × Af → ℂ := fun y =>
    (a s y.1 * a' s (y.1⁻¹ * infinite k G x)) * (e y.2 * b (y.2⁻¹ * finite k G x))
  change (∫ y, F y ∂mInf.prod mFin) = _
  rw [← U.productMeasure]
  let E := (split k G).toHomeomorph.toMeasurableEquiv
  change (∫ y, F y ∂Measure.map E Measure.haar) = _
  rw [integral_map_equiv E F]
  apply integral_congr_ae
  filter_upwards with y
  change (a s (infinite k G y) * a' s ((infinite k G y)⁻¹ * infinite k G x)) *
    (e (finite k G y) * b ((finite k G y)⁻¹ * finite k G x)) =
    (a s (infinite k G y) * e (finite k G y)) *
      (a' s (infinite k G (y⁻¹ * x)) * b (finite k G (y⁻¹ * x)))
  simp only [map_mul, map_inv]
  ring

set_option maxHeartbeats 1400000 in
/-- A finite sum of adelic convolutions acts by a trace-class operator on
the compact positive rational quotient. -/
theorem isTraceClass_similitudeIntegratedAction_of_finiteConvolutionSum
    (i : (T).toGrp ⟶ G) (d : SimilitudeTraceNormalization k G i)
    (f : C_c(A, ℂ)) (hf : SimilitudeFiniteConvolutionSum k G f) :
    IsTraceClass (similitudeIntegratedAction k G i d f) := by
  let := d.finiteIndex
  let := d.rightInvariant
  let e := splitTorus.gmIso (Spec (CommRingCat.of k))
  let haar : Measure A := Measure.haar
  let π := haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central
  let hn := norm_haarQuotientL2BoundedRightAction k G T i d.injective PUnit e d.central
  let hm := haarQuotientL2Orbit_aestronglyMeasurable k G T i d.injective PUnit e d.central haar
  obtain ⟨m, a, b, hsum⟩ := hf
  let w (s : Fin m) : A → ℂ := fun x => ∫ y, a s y * b s (y⁻¹ * x) ∂haar
  have hconv := groupSchemeCompactQuotientL2TraceClass k G T i d.injective PUnit e d.central d.compact
  obtain ⟨hI, ht⟩ := exists_isTraceClass_integratedIsometricAction_finsetSum haar π hn hm
    Finset.univ w fun s _ => hconv (a s) (b s)
  have heq : (f : A → ℂ) = ∑ s : Fin m, w s := by
    funext x
    simpa only [Finset.sum_apply] using hsum x
  let hfI : Integrable f haar := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  change IsTraceClass (integratedIsometricAction haar π hn hm f hfI)
  rwa [integratedIsometricAction_congr haar π hn hm heq hfI hI]

end Langlands.BaseChange.Unitary
