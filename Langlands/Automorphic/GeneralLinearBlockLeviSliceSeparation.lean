import Langlands.Automorphic.GeneralLinearNormOneBlockSeparation
import Langlands.Global.AdelicBlockLeviInclusionCoordinates
import Langlands.Global.AdelicNormOneCanonicalCuspidalClass

/-! # Separation on the norm-one quotient of a standard block Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField
open scoped CategoryTheory.MonObj NNReal ENNReal

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearStandardFamily

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.GeneralLinear (BlockShape)

variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)

local notation "𝕜" => CommRingCat.of F
local notation "M" => StandardParabolicFamily.M (family F n) (blockIndex F n B)
local notation "Gᵢ" i => groupScheme (Fin (B.size i)) 𝕜

private local instance (r : ℕ) : IsAffine (groupScheme (Fin r) 𝕜).X.left :=
  isAffine_groupScheme (Fin r) _

private local instance (r : ℕ) : LocallyOfFiniteType (groupScheme (Fin r) 𝕜).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin r)).smooth
  inferInstance

set_option maxHeartbeats 1000000 in
private theorem blockLevi_measurePreserving :
    ∃ c : ℝ≥0, 0 < c ∧
      MeasurePreserving (blockLeviNormOneQuotientEquiv F B)
        (normOneRationalQuotientHaarMeasure F M)
        ((c : ℝ≥0∞) • Measure.pi
          (fun i : Fin B.length => normOneRationalQuotientHaarMeasure F (Gᵢ i))) := by
  obtain ⟨c, hc, hmap⟩ := blockLeviNormOneProductMeasure F B
  refine ⟨c, hc, ?_⟩
  exact ⟨(blockLeviNormOneQuotientEquiv F B).measurable, hmap⟩

end Langlands.Global.GeneralLinearStandardFamily

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  AdelicGroupPoints GeneralLinearGroupPoints GeneralLinearStandardFamily LeftCosetSpace
  Langlands.Automorphic.GroupSchemeFunctions RestrictionSplitCentre PositiveRealTorus

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {n k : ℕ}
  (d : Fin (k + 1) → ℕ) (hd : ∑ i, (d i + 1) = n)

private abbrev datumShape : Langlands.GeneralLinear.BlockShape n :=
  ⟨k + 1, fun i => d i + 1, fun i => Nat.succ_pos (d i), hd⟩

local notation "B" => datumShape d hd
local notation "𝕜" => CommRingCat.of F
local notation "M" => StandardParabolicFamily.M (family F n) (blockIndex F n B)
local notation "Gᵢ" i => groupScheme (Fin (d i + 1)) 𝕜
local notation "νM" => normOneRationalQuotientHaarMeasure F M
local notation "Qᵢ" i => NormOneRationalQuotient F (Gᵢ i)
local notation "νᵢ" i => normOneRationalQuotientHaarMeasure F (Gᵢ i)
local notation "νπ" => Measure.pi (fun i : Fin (k + 1) => νᵢ i)
local notation "e" => blockLeviNormOneQuotientEquiv F B

private local instance (r : ℕ) : IsAffine (groupScheme (Fin r) 𝕜).X.left :=
  isAffine_groupScheme (Fin r) _

private local instance (r : ℕ) : LocallyOfFiniteType (groupScheme (Fin r) 𝕜).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin r)).smooth
  inferInstance

private theorem mk_insertNth_out {l : ℕ} {A : Fin (l + 1) → Type}
    [∀ j, Group (A j)] (Γ : ∀ j, Subgroup (A j)) (i : Fin (l + 1))
    (t : LeftCosetSpace (Γ i)) (y : ∀ j : Fin l, LeftCosetSpace (Γ (i.succAbove j))) :
    (fun j => mk (Γ j) (i.insertNth t.out (fun a => (y a).out) j)) = i.insertNth t y := by
  funext j
  refine i.succAboveCases ?_ (fun a => ?_) j
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    exact Quotient.out_eq t
  · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    exact Quotient.out_eq (y a)

private def blockLeviSliceBase (i : Fin (k + 1)) (y : ∀ j : Fin k, Qᵢ (i.succAbove j)) :
    normOneSubgroup F M :=
  (blockLeviNormOneEquiv F B).symm (i.insertNth 1 fun j => (y j).out)

private def blockLeviSlice (f : AdelicGroupPoints F M → ℂ)
    (i : Fin (k + 1)) (y : ∀ j : Fin k, Qᵢ (i.succAbove j)) :
    AdelicGroupPoints F (Gᵢ i) → ℂ :=
  fun x => f (map F (Gᵢ i) M (blockLeviBlockInclusion F B i) x *
    (blockLeviSliceBase F d hd i y).val)

set_option maxHeartbeats 2000000 in
omit [CompactSpace (AdeleQuotient F)] in
private theorem blockLevi_slice_restriction
    (f : AdelicGroupPoints F M → ℂ)
    (hInv : IsLeftInvariantUnder F M (rationalSubgroup F M) f)
    (i : Fin (k + 1)) (y : ∀ j : Fin k, Qᵢ (i.succAbove j)) :
    (fun t => normOneRationalRestriction f ((e).symm (i.insertNth t y))) =
      normOneRationalRestriction (blockLeviSlice F d hd f i y) := by
  funext t
  let m := blockLeviSliceBase F d hd i y
  let u := mapNormOne F (Gᵢ i) M (blockLeviBlockInclusion F B i) t.out * m
  have hcoords : blockLeviNormOneEquiv F B u = i.insertNth t.out (fun j => (y j).out) := by
    change blockLeviNormOneEquiv F B
      (mapNormOne F (Gᵢ i) M (blockLeviBlockInclusion F B i) t.out * m) = _
    rw [map_mul, blockLeviNormOneEquiv_blockLeviBlockInclusion F B i t.out]
    change Pi.mulSingle i t.out * blockLeviNormOneEquiv F B ((blockLeviNormOneEquiv F B).symm
      (i.insertNth 1 fun j => (y j).out)) = _
    rw [ContinuousMulEquiv.apply_symm_apply]
    funext j
    refine i.succAboveCases ?_ (fun l => ?_) j
    · simp only [Pi.mul_apply, Pi.mulSingle_eq_same, Fin.insertNth_apply_same, mul_one]
    · simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne (Fin.succAbove_ne i l),
        Fin.insertNth_apply_succAbove, one_mul]
  let Γ (j : Fin (k + 1)) := rationalNormOneSubgroup F (Gᵢ j)
  have hu₁ := blockLeviNormOneQuotientEquiv_mk F B u
  have hu₂ := congrArg (fun (z : ∀ j, normOneSubgroup F (Gᵢ j)) j => mk (Γ j) (z j)) hcoords
  have hu₃ := mk_insertNth_out Γ i t y
  have hu : e (mk (rationalNormOneSubgroup F M) u) = i.insertNth t y := hu₁.trans (hu₂.trans hu₃)
  have huv := congrArg (e).symm hu.symm
  have hut : (e).symm (i.insertNth t y) = mk (rationalNormOneSubgroup F M) u :=
    huv.trans ((e).symm_apply_apply _)
  rw [hut, normOneRationalRestriction_mk hInv]
  rfl

private theorem ae_integrable_sq_norm_insertNth {l : ℕ} {Y : Fin (l + 1) → Type}
    [∀ j, MeasurableSpace (Y j)] (measures : ∀ j, Measure (Y j))
    [∀ j, SigmaFinite (measures j)] (g : (∀ j, Y j) → ℂ)
    (hg : MemLp g 2 (Measure.pi measures)) (i : Fin (l + 1)) :
    ∀ᵐ y ∂Measure.pi (fun j => measures (i.succAbove j)),
      Integrable (fun t => ‖g (i.insertNth t y)‖ ^ 2) (measures i) := by
  let a := (MeasurableEquiv.piFinSuccAbove Y i).symm
  have ha : MeasurePreserving a ((measures i).prod (Measure.pi (fun j => measures (i.succAbove j))))
      (Measure.pi measures) := (measurePreserving_piFinSuccAbove measures i).symm
  have hg₂ := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  exact (ha.integrable_comp_of_integrable hg₂).prod_left_ae

set_option maxHeartbeats 1000000 in
omit [CompactSpace (AdeleQuotient F)] in
private theorem isLeftInvariantUnder_blockLeviBlockInclusion
    (f : AdelicGroupPoints F M → ℂ)
    (hInv : IsLeftInvariantUnder F M (rationalSubgroup F M) f)
    (i : Fin (k + 1)) (m : AdelicGroupPoints F M) :
    IsLeftInvariantUnder F (Gᵢ i) (rationalSubgroup F (Gᵢ i))
      (fun x => f (AdelicGroupPoints.map F (Gᵢ i) M (blockLeviBlockInclusion F B i) x * m)) := by
  intro r hr x
  let b := blockLeviBlockInclusion F B i
  let inclusion := AdelicGroupPoints.map F (Gᵢ i) M b
  have hrM : inclusion r ∈ AdelicGroupPoints.rationalSubgroup F M := by
    obtain ⟨q, hq⟩ := hr
    rw [← hq]
    exact ⟨(Gᵢ i).affinePointsTarget b (CommAlgCat.of F F) q,
      DFunLike.congr_fun (rational_naturality F (Gᵢ i) b) q⟩
  change f (inclusion (r * x) * m) = f (inclusion x * m)
  rw [map_mul, mul_assoc]
  exact hInv (inclusion r) hrM (inclusion x * m)

set_option maxHeartbeats 2000000 in
omit [CompactSpace (AdeleQuotient F)] in
private theorem blockLevi_canonical_slices
    (f : AdelicGroupPoints F M → ℂ) (hf : Continuous f)
    (hInv : IsLeftInvariantUnder F M (rationalSubgroup F M) f)
    (hCusp : HasZeroProperParabolicConstantTerms f)
    (g : (∀ j, Qᵢ j) → ℂ) (hg : MemLp g 2 νπ)
    (hgEq : ∀ x, g x = normOneRationalRestriction f ((e).symm x))
    (i : Fin (k + 1)) :
    ∀ᵐ y ∂Measure.pi (fun j : Fin k => νᵢ (i.succAbove j)),
      ∃ w : Lp ℂ 2 (canonicalMeasure F (Gᵢ i)),
        w ∈ canonicalFullAEL2CuspidalSubmodule F (Gᵢ i) centralSplitTorusCharacter
          parabolicDynamic (isConnectedReductive_generalLinear F (Fin (d i + 1))) ∧
        (fun t => g (i.insertNth t y)) =ᵐ[νᵢ i] ⇑(canonicalToNormOneL2 F (d i) w) := by
  have hy₂ := ae_integrable_sq_norm_insertNth (fun j => νᵢ j) g hg i
  filter_upwards [hy₂] with y hy
  let m := blockLeviSliceBase F d hd i y
  let inclusion := AdelicGroupPoints.map F (Gᵢ i) M (blockLeviBlockInclusion F B i)
  let fᵢ := blockLeviSlice F d hd f i y
  have hfi : Continuous fᵢ := hf.comp (inclusion.continuous.mul continuous_const)
  have hiInv : IsLeftInvariantUnder F (Gᵢ i) (rationalSubgroup F (Gᵢ i)) fᵢ :=
    isLeftInvariantUnder_blockLeviBlockInclusion F d hd f hInv i m.val
  let gi := normOneRationalRestriction (F := F) (G := Gᵢ i) fᵢ
  have hs : (fun t => g (i.insertNth t y)) = gi :=
    (funext fun t => hgEq (i.insertNth t y)).trans (blockLevi_slice_restriction F d hd f hInv i y)
  have hgi : Continuous gi := continuous_normOneRationalRestriction (F := F) (G := Gᵢ i) hfi hiInv
  have hiLp : MemLp gi 2 (νᵢ i) := by
    rw [memLp_two_iff_integrable_sq_norm hgi.aestronglyMeasurable]
    simpa only [← hs] using hy
  let hGi := isConnectedReductive_generalLinear F (Fin (d i + 1))
  have hiCusp : HasZeroProperParabolicConstantTerms fᵢ :=
    adelicBlockLeviSliceCuspidality F B f hf hInv hCusp i m.val
  obtain ⟨w, hw, hEq⟩ := adelicNormOneCanonicalCuspidalClass F (Gᵢ i) hGi
    fᵢ hfi hiInv hiCusp hiLp
  refine ⟨w, hw, ?_⟩
  rw [hs]
  exact hEq.trans (Lp.coeFn_compMeasurePreserving w
    (measurePreserving_canonicalNormOneQuotientHomeomorph F (Gᵢ i) hGi)).symm

private theorem memLp_comp_symm_of_scaled {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (E : α ≃ᵐ β) (source : Measure α) (target : Measure β) (c : ℝ≥0) (hc : 0 < c)
    (hE : MeasurePreserving E source ((c : ℝ≥0∞) • target)) (f : α → ℂ)
    (hf : MemLp f 2 source) : MemLp (f ∘ E.symm) 2 target := by
  have hscaled := hf.comp_measurePreserving hE.symm
  have hscale : c⁻¹ • ((c : ℝ≥0∞) • target) = target := by
    change c⁻¹ • (c • target) = target
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  exact hscale ▸ hscaled.smul_measure_nnreal (c := c⁻¹)

private theorem integral_eq_zero_of_scaled {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (E : α ≃ᵐ β) (source : Measure α) (target : Measure β) (c : ℝ≥0) (hc : 0 < c)
    (hE : MeasurePreserving E source ((c : ℝ≥0∞) • target)) (f : β → ℂ)
    (hf : ∫ x, f (E x) ∂source = 0) : ∫ x, f x ∂target = 0 := by
  rw [hE.integral_comp', integral_smul_measure] at hf
  have hpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  exact (smul_eq_zero.mp hf).resolve_left (by simpa using hpos.ne')

/-- A square-integrable cuspidal function on the norm-one standard Levi quotient
vanishes almost everywhere if all products of realized block coefficients pair to zero. -/
def GeneralLinearBlockLeviSliceSeparationStatement : Prop :=
  ∀ (f : AdelicGroupPoints F M → ℂ), Continuous f →
    IsLeftInvariantUnder F M (rationalSubgroup F M) f →
    HasZeroProperParabolicConstantTerms f → MemLp (normOneRationalRestriction f) 2 νM →
    (∀ (S : ∀ i, CuspidalOperatorRealization F (d i)),
      (∀ i, CuspidalPairPoles.IsTrivialOnSplitCentre (S i)) →
      ∀ v : ∀ i, (S i).Space,
        ∫ q, normOneRationalRestriction f q * starRingEnd ℂ (∏ i,
          ContinuousRationalFunctions.evaluate F (d i + 1) ((S i).realization.toContinuous (v i))
            (adelicHomeomorph F (d i + 1) (e q i).out.val)) ∂νM = 0) →
    normOneRationalRestriction f =ᵐ[νM] 0

set_option maxHeartbeats 6000000 in
theorem generalLinearBlockLeviSliceSeparation :
    GeneralLinearBlockLeviSliceSeparationStatement F d hd := by
  classical
  intro f hf hInv hCusp hLp hTest
  obtain ⟨c, hc, he⟩ := blockLevi_measurePreserving F B
  let g : (∀ i, Qᵢ i) → ℂ := normOneRationalRestriction f ∘ (e).symm
  have hge (q : NormOneRationalQuotient F M) : g (e q) = normOneRationalRestriction f q :=
    congrArg (normOneRationalRestriction f) ((e).symm_apply_apply q)
  have hg : MemLp g 2 νπ := memLp_comp_symm_of_scaled e νM νπ c hc he _ hLp
  have hSlices := blockLevi_canonical_slices F d hd f hf hInv hCusp g hg (fun _ => rfl)
  have hscale := integral_eq_zero_of_scaled e νM νπ c hc he
  have hzero : g =ᵐ[νπ] 0 := by
    refine generalLinearNormOneBlockSeparation_ae F d g hg hSlices ?_
    intro S hS v
    have hT := hTest S hS v
    let ψ : (∀ i, Qᵢ i) → ℂ := fun x => starRingEnd ℂ (∏ i,
      ContinuousRationalFunctions.evaluate F (d i + 1) ((S i).realization.toContinuous (v i))
        (adelicHomeomorph F (d i + 1) (x i).out.val))
    change (∫ x, g x * ψ x ∂νπ) = 0
    apply hscale (fun x => g x * ψ x)
    calc
      ∫ q, g (e q) * ψ (e q) ∂νM =
          ∫ q, normOneRationalRestriction f q * ψ (e q) ∂νM :=
        integral_congr_ae (Filter.Eventually.of_forall fun q => congrArg (· * ψ (e q)) (hge q))
      _ = 0 := hT
  have hz : ∀ᵐ q ∂νM, g (e q) = 0 :=
    he.quasiMeasurePreserving.ae (ae_smul_measure hzero (c : ℝ≥0∞))
  filter_upwards [hz] with q hq
  exact (hge q).symm.trans hq

end Langlands.Automorphic.DiscreteHeckeIsolation
