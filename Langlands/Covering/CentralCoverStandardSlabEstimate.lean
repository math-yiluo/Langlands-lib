import Langlands.Covering.CentralCoverStandardCosetShift
import Langlands.Covering.CentralCoverStandardShiftIntegral
import Langlands.Global.AdelicStandardSlabEstimate

/-! # Slab estimate on the lifted standard coset space -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped BigOperators CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
  StandardConstantTerm StandardParabolicFamily WeightedSiegel LeftCosetSpace
open Langlands.Analysis Langlands.Analysis.L2IndependentSlabs

/-- The pointwise residual of the monic polynomial for a left translation. -/
def coverResidualFun {E : Type*} [Group E] (b : E) {m : ℕ} (p : Fin m → ℂ) (f : E → ℂ) : E → ℂ :=
  fun x => f (b ^ m * x) + ∑ q, p q * f (b ^ (q : ℕ) * x)

namespace CoverStandardRadicalLifts

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)
  (j : CoverStandardRadicalLifts 𝓕 π σ)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G 𝓕.i 𝓕.ν
local notation "V[" J "]" => adelicPoints F G (standardUnipotent 𝓕.i 𝓕.ν (Subtype.val J))
local notation "p₀" => Standard.parabolicHom 𝓕.i 𝓕.ν ∅
local notation "ΓP" => parabolicPrincipalSubgroup F p₀
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ p₀)
local notation "D̃" => π ⁻¹' fundamentalDomain ΓP (isDiscrete_parabolicPrincipalSubgroup F p₀)
local notation "μ" => coverHaarMeasure hπ
local notation "mW[" W "]" => coverStandardWeightedHaar 𝓕.i 𝓕.ν hπ W

private theorem coverStandardWeightedHaar_apply (W : A → ℝ≥0∞) {B : Set E} (hB : MeasurableSet B) :
    mW[W] B = ∫⁻ x in D̃, B.indicator (W ∘ π) x ∂μ := by
  rw [coverStandardWeightedHaar, withDensity_apply _ hB, lintegral_indicator hB]

include hσ in
private theorem coverStandardWeightedHaar_preimage_mul_left (J : Idx) (b : E)
    (hb : 𝓕.IsLeviNormalizingPoint J.1 (π b))
    {W : A → ℝ≥0∞} (hWm : Measurable W)
    (hWH : ∀ l ∈ cosetSubgroup F G 𝓕.i 𝓕.ν J.1, ∀ x, W (l * x) = W x)
    (κ : ℝ≥0∞) (hW : ∀ x, W x = κ * W (π b * x))
    {B : Set E} (hB : MeasurableSet B) (hBH : CosetSpaceShift.IsInvariantSet (j.coverCosetSubgroup J) B) :
    haveI : LocallyCompactSpace V[J] :=
      (isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν J.1).locallyCompactSpace
    mW[W] ((b * ·) ⁻¹' B) =
      κ * (mulEquivHaarChar (conjPoints F G (π b) hb.2.1 hb.2.2) : ℝ≥0∞) * mW[W] B := by
  let : LocallyCompactSpace V[J] :=
    (isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν J.1).locallyCompactSpace
  have hbm : Measurable fun x : E => b * x := (continuous_const.mul continuous_id).measurable
  rw [coverStandardWeightedHaar_apply hπ W (hbm hB), coverStandardWeightedHaar_apply hπ W hB]
  let φ := B.indicator (W ∘ π)
  have hφm : Measurable φ := (hWm.comp hπ.isCoveringMap.continuous.measurable).indicator hB
  have hφInv (l : E) (hl : l ∈ j.coverCosetSubgroup J) (x : E) : φ (l * x) = φ x := by
    have hlπ := j.coverCosetSubgroup_le_comap hσ J hl
    dsimp only [φ]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, indicator_of_mem ((hBH l hl x).mpr hx)]
      simp only [Function.comp_apply, map_mul, hWH _ hlπ]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun hy => hx ((hBH l hl x).mp hy))]
  have hpt (x : E) : ((b * ·) ⁻¹' B).indicator (W ∘ π) x = κ * φ (b * x) := by
    by_cases hx : b * x ∈ B
    · have hpre : x ∈ (b * ·) ⁻¹' B := hx
      simp only [indicator_of_mem hpre, φ, indicator_of_mem hx, Function.comp_apply, map_mul]
      exact hW (π x)
    · have hpre : x ∉ (b * ·) ⁻¹' B := hx
      simp only [indicator_of_notMem hpre, φ, indicator_of_notMem hx, mul_zero]
  have hs := coverStandardShiftIntegral hπ 𝓕.i 𝓕.ν hσ
    𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic J.1 J.2 (j.lift J) (j.isLift J)
    b hb.1 hb.2.1 hb.2.2 φ hφm
    (fun l hl => hφInv l (Subgroup.mem_sup_left hl))
    (fun w => hφInv (j.lift J w) (Subgroup.mem_sup_right ⟨w, rfl⟩))
  have hφb : Measurable (fun x => φ (b * x)) := hφm.comp hbm
  calc
    _ = ∫⁻ x in D̃, κ * φ (b * x) ∂μ := lintegral_congr hpt
    _ = κ * ∫⁻ x in D̃, φ (b * x) ∂μ := lintegral_const_mul κ hφb
    _ = _ := by rw [hs, mul_assoc]

/-- The weighted quotient shift with norm factor given by the square root
of the product of the weight factor and the base radical Haar character. -/
def coverRenormalizingShift (J : Idx) (b : E) (hb : IsLiftedLeviNormalizingPoint (π := π) J b)
    {W : A → ℝ≥0∞} (hWm : Measurable W)
    (hWH : ∀ l ∈ cosetSubgroup F G 𝓕.i 𝓕.ν J.1, ∀ x, W (l * x) = W x)
    (κ : ℝ≥0) (hκ : 0 < κ) (hW : ∀ x, W x = κ * W (π b * x))
    (ht : E → ℝ) (htm : Measurable ht)
    (htH : ∀ l ∈ j.coverCosetSubgroup J, ∀ x, ht (l * x) = ht x)
    (htb : ∀ x, ht (b * x) = ht x + 1) :
    L2RenormalizingShift (Measure.map (CosetSpaceShift.mk (j.coverCosetSubgroup J)) mW[W]) := by
  let : LocallyCompactSpace V[J] :=
    (isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν J.1).locallyCompactSpace
  let c := mulEquivHaarChar (conjPoints F G (π b) hb.1.2.1 hb.1.2.2)
  refine CosetSpaceShift.renormalizingShift (j.coverCosetSubgroup J) mW[W] b
    (fun _ hx => j.conj_mem_coverCosetSubgroup hπ hσ J b hb hx)
    (NNReal.sqrt (κ * c)) (NNReal.sqrt_pos.mpr (mul_pos hκ (mulEquivHaarChar_pos _))) ?_
    ht htm htH htb
  intro B hB hBH
  rw [j.coverStandardWeightedHaar_preimage_mul_left hπ hσ J b hb.1 hWm hWH κ hW hB hBH,
    NNReal.sq_sqrt, ENNReal.coe_mul]

/-- The slab recurrence for left invariant functions on the covering,
with a leading coefficient that dominates the lower coefficients in the
norms of the renormalized shifts. -/
def CoverStandardSlabEstimateStatement : Prop :=
  ∀ (hπ : IsFiniteCentralCovering π), IsRationalLift π σ →
    ∀ (J : Idx) (I : Type w) [Fintype I] [DecidableEq I] (b : I → E)
      (hb : ∀ k, IsLiftedLeviNormalizingPoint (π := π) J (b k)),
    ∀ (W : A → ℝ≥0∞), Measurable W →
      (∀ l ∈ cosetSubgroup F G 𝓕.i 𝓕.ν J.1, ∀ x, W (l * x) = W x) →
    ∀ (κ : I → ℝ≥0), (∀ k, 0 < κ k) → (∀ k x, W x = κ k * W (π (b k) * x)) →
    ∀ (ht : I → E → ℝ), (∀ k, Measurable (ht k)) →
      (∀ k, ∀ l ∈ j.coverCosetSubgroup J, ∀ x, ht k (l * x) = ht k x) →
      (∀ k l x, ht l (b k * x) = ht l x + if k = l then 1 else 0) →
    ∀ (m : I → ℕ) (p : ∀ k, Fin (m k) → ℂ),
    haveI : LocallyCompactSpace V[J] :=
      (isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν J.1).locallyCompactSpace
    let c k := NNReal.sqrt (κ k * mulEquivHaarChar (conjPoints F G (π (b k)) (hb k).1.2.1 (hb k).1.2.2))
    (∀ k, ∑ q, ‖p k q‖ * (c k : ℝ) ^ (q : ℕ) < (c k : ℝ) ^ m k) →
    let μframe := coverStandardWeightedHaar 𝓕.i 𝓕.ν hπ W
    let μpos := μframe.restrict {x | ∀ k, 0 < ht k x}
    let μbox := μframe.restrict {x | ∀ k, 0 < ht k x ∧ ht k x ≤ m k}
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {φ : E → ℂ}, Measurable φ →
      (∀ l ∈ j.coverCosetSubgroup J, ∀ x, φ (l * x) = φ x) →
      MemLp φ 2 μbox → (∀ k, MemLp (coverResidualFun (b k) (p k) φ) 2 μpos) →
      MemLp φ 2 μpos ∧
      lpNorm φ 2 μpos ≤ C * (lpNorm φ 2 μbox + ∑ k, lpNorm (coverResidualFun (b k) (p k) φ) 2 μpos)

set_option maxHeartbeats 850000 in
theorem coverStandardSlabEstimate : j.CoverStandardSlabEstimateStatement.{u, v, w} := by
  intro hπ hσ J I _ _ b hb W hWm hWH κ hκ hW ht htm htH hta m p c hsmall
  set Hs := j.coverCosetSubgroup J
  set μW := coverStandardWeightedHaar 𝓕.i 𝓕.ν hπ W
  set μX := Measure.map (CosetSpaceShift.mk Hs) μW
  have hconj (k : I) : ∀ h ∈ Hs, b k * h * (b k)⁻¹ ∈ Hs := fun _ hh =>
    j.conj_mem_coverCosetSubgroup hπ hσ J (b k) (hb k) hh
  let t : Finset I := Finset.univ
  let Sh : (↑t : Type _) → L2RenormalizingShift μX := fun k =>
    j.coverRenormalizingShift hπ hσ J (b k.1) (hb k.1) hWm hWH
      (κ k.1) (hκ k.1) (hW k.1) (ht k.1) (htm k.1) (htH k.1)
      (fun x => by simpa using hta k.1 k.1 x)
  have hind : Independent Sh := by
    intro k l hkl x
    induction x using Quotient.inductionOn with
    | h g =>
      have hne : k.1 ≠ l.1 := fun h => hkl (Subtype.ext h)
      change ht l.1 (b k.1 * g) = ht l.1 g
      simp [hta k.1 l.1 g, hne]
  have hsmall' : ∀ k : (↑t : Type _),
      (Sh k).lowerMass (p k.1) < ((Sh k).factor : ℝ) ^ m k.1 :=
    fun k => hsmall k.1
  obtain ⟨C, hC1, hC⟩ := l2IndependentSlabs Sh hind m p hsmall'
  refine ⟨C, hC1, fun {φ} hφm hφH hbox hres => ?_⟩
  let φX := CosetSpaceShift.lift Hs φ hφH
  have hφX : StronglyMeasurable φX := (CosetSpaceShift.measurable_lift Hs hφH hφm).stronglyMeasurable
  have hpos_pre : CosetSpaceShift.mk Hs ⁻¹' positiveRegion Sh = {g | ∀ k, 0 < ht k g} := by
    ext g
    simp only [positiveRegion, L2RenormalizingShift.positive, mem_preimage, mem_iInter, mem_Ioi,
      mem_ofPred_eq]
    constructor
    · intro h k
      exact h ⟨k, Finset.mem_univ k⟩
    · intro h k
      exact h k.1
  have hbox_pre : CosetSpaceShift.mk Hs ⁻¹' boundaryBox Sh m =
      {g | ∀ k, 0 < ht k g ∧ ht k g ≤ m k} := by
    ext g
    simp only [boundaryBox, L2RenormalizingShift.slab, mem_preimage, mem_iInter, mem_Ioc,
      mem_ofPred_eq]
    constructor
    · intro h k
      exact h ⟨k, Finset.mem_univ k⟩
    · intro h k
      exact h k.1
  have hposX : μX.restrict (positiveRegion Sh) =
      Measure.map (CosetSpaceShift.mk Hs) (μW.restrict {g | ∀ k, 0 < ht k g}) := by
    rw [CosetSpaceShift.restrict_map_mk Hs μW (measurable_positiveRegion Sh), hpos_pre]
  have hboxX : μX.restrict (boundaryBox Sh m) =
      Measure.map (CosetSpaceShift.mk Hs) (μW.restrict {g | ∀ k, 0 < ht k g ∧ ht k g ≤ m k}) := by
    rw [CosetSpaceShift.restrict_map_mk Hs μW (measurable_boundaryBox Sh m), hbox_pre]
  have hresComp (k : (↑t : Type _)) :
      (Sh k).residual (p k.1) φX ∘ CosetSpaceShift.mk Hs = coverResidualFun (b k.1) (p k.1) φ := by
    funext g
    simp only [Function.comp_apply, L2RenormalizingShift.residual, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coverResidualFun]
    change φX ((CosetSpaceShift.shift Hs (b k.1) (hconj k.1))^[m k.1] (CosetSpaceShift.mk Hs g)) +
        ∑ q, p k.1 q * φX ((CosetSpaceShift.shift Hs (b k.1) (hconj k.1))^[(q : ℕ)]
          (CosetSpaceShift.mk Hs g)) = _
    simp only [CosetSpaceShift.shift_iterate_mk]
    rfl
  have hresm (k : (↑t : Type _)) : Measurable ((Sh k).residual (p k.1) φX) := by
    unfold L2RenormalizingShift.residual
    refine Measurable.add (hφX.measurable.comp ((Sh k).measurable_shift.iterate _)) ?_
    have hs := Finset.measurable_sum
      (f := fun (q : Fin (m k.1)) (x : CosetSpaceShift.Space Hs) =>
        (p k.1 q • φX ∘ (Sh k).shift^[(q : ℕ)]) x) Finset.univ fun q _ =>
      ((hφX.measurable.comp ((Sh k).measurable_shift.iterate _)).const_smul _)
    convert hs using 1
    ext x
    simp only [Finset.sum_apply]
  have hres_eLp (k : (↑t : Type _)) :
      eLpNorm ((Sh k).residual (p k.1) φX) 2 (μX.restrict (positiveRegion Sh)) =
        eLpNorm (coverResidualFun (b k.1) (p k.1) φ) 2 (μW.restrict {g | ∀ k, 0 < ht k g}) := by
    rw [hposX, eLpNorm_map_measure (hresm k).aestronglyMeasurable
      (CosetSpaceShift.measurable_mk Hs).aemeasurable, hresComp]
  have hres_mem (k : (↑t : Type _)) :
      MemLp ((Sh k).residual (p k.1) φX) 2 (μX.restrict (positiveRegion Sh)) ↔
        MemLp (coverResidualFun (b k.1) (p k.1) φ) 2 (μW.restrict {g | ∀ k, 0 < ht k g}) := by
    rw [hposX, memLp_map_measure_iff (hresm k).aestronglyMeasurable
      (CosetSpaceShift.measurable_mk Hs).aemeasurable, hresComp]
  have hboxmem : MemLp φX 2 (μX.restrict (boundaryBox Sh m)) := by
    rw [hboxX, CosetSpaceShift.memLp_lift_iff Hs _ 2 hφH hφm]
    exact hbox
  obtain ⟨hmem, hle⟩ := hC hφX hboxmem fun k => (hres_mem k).mpr (hres k.1)
  have hposmem : MemLp φ 2 (μW.restrict {g | ∀ k, 0 < ht k g}) := by
    rw [hposX, CosetSpaceShift.memLp_lift_iff Hs _ 2 hφH hφm] at hmem
    exact hmem
  refine ⟨hposmem, ?_⟩
  have e1 : lpNorm φX 2 (μX.restrict (positiveRegion Sh)) =
      lpNorm φ 2 (μW.restrict {g | ∀ k, 0 < ht k g}) := by
    rw [lpNorm, lpNorm, hposX, CosetSpaceShift.eLpNorm_lift Hs _ 2 hφH hφm]
  have e2 : lpNorm φX 2 (μX.restrict (boundaryBox Sh m)) =
      lpNorm φ 2 (μW.restrict {g | ∀ k, 0 < ht k g ∧ ht k g ≤ m k}) := by
    rw [lpNorm, lpNorm, hboxX, CosetSpaceShift.eLpNorm_lift Hs _ 2 hφH hφm]
  have e3 : ∑ k : (↑t : Type _), lpNorm ((Sh k).residual (p k.1) φX) 2
        (μX.restrict (positiveRegion Sh)) =
      ∑ k, lpNorm (coverResidualFun (b k) (p k) φ) 2 (μW.restrict {g | ∀ k, 0 < ht k g}) := by
    simp only [lpNorm, hres_eLp]
    exact Finset.sum_coe_sort Finset.univ
      (fun k => (eLpNorm (coverResidualFun (b k) (p k) φ) 2
        (μW.restrict {g | ∀ k, 0 < ht k g})).toReal)
  rw [e1, e2, e3] at hle
  exact hle

end CoverStandardRadicalLifts

end Langlands.Covering.CentralCover
