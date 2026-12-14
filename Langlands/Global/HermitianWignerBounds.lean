import Langlands.Global.WignerOverlap
import Langlands.Global.HermitianBoxFourier

/-! # Wigner estimates for Hermitian frame tests -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura Set Filter
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal.SchwartzBruhatProof Langlands.Automorphic.CuspidalWhittaker
variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology

variable (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
local notation "P" => adelicFramePairing σ a
local notation "F" => phaseFourier (frameHaar b) P
local notation "μ₀" => frameHaar b

open RationalLattice AdelicGroupPoints

private theorem dense_finite_frame : DenseRange (frameExtension (B := B) Af) := by
  let c := finBasis ℚ (B × B × B)
  let e := finiteFrameRow c
  have hd : DenseRange (fun z : Fin (finrank ℚ (B × B × B)) → ℚ => fun i => algebraMap ℚ Af (z i)) :=
    DenseRange.piMap fun _ => denseRange_finiteAdeles_algebraMap ℚ
  refine (e.symm.surjective.denseRange.comp hd e.symm.continuous).mono ?_
  rintro _ ⟨z,rfl⟩
  refine ⟨c.equivFun.symm z, e.injective ?_⟩
  rw [Function.comp_apply, Homeomorph.apply_symm_apply]
  funext i
  change (extendedFrameBasis c Af).equivFun _ i = _
  rw [extendedFrameBasis_rational, LinearEquiv.apply_symm_apply]

/-- A compact set of finite triples fits in one product of three copies
of the same completed rational lattice. -/
theorem exists_frameBox_cover {K : Set Xf} (hK : IsCompact K) :
    ∃ L : Submodule ℤ B, Submodule.IsLattice ℚ L ∧ K ⊆ frameBox L := by
  let c := finBasis ℚ B
  let L := Submodule.span ℤ (range c)
  let : Submodule.IsLattice ℚ L := ⟨Submodule.fg_span (finite_range c),
    eq_top_iff.mpr (c.span_eq.ge.trans (Submodule.span_mono Submodule.subset_span))⟩
  have ho := (frameBox_compact_open L).2
  let V := fun y : B × B × B => (fun x : Xf => x - frameExtension Af y) ⁻¹' frameBox L
  have hv (y) : IsOpen (V y) := ho.preimage (continuous_id.sub continuous_const)
  have hc : K ⊆ ⋃ y, V y := by
    intro x _
    obtain ⟨_,hy,y,rfl⟩ := mem_closure_iff.mp (dense_finite_frame x)
      ((fun z => x - z) ⁻¹' frameBox L) (ho.preimage (continuous_const.sub continuous_id))
      (by simpa using (show (0 : Xf) ∈ frameBox L from ⟨(completedIntegralLattice L).zero_mem,
        (completedIntegralLattice L).zero_mem, (completedIntegralLattice L).zero_mem⟩))
    exact mem_iUnion.mpr ⟨y,hy⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V hv hc
  let S := Prod.fst '' (s : Set (B × B × B)) ∪ (fun y => y.2.1) '' (s : Set (B × B × B)) ∪
    (fun y => y.2.2) '' (s : Set (B × B × B))
  have hS : S.Finite := (((s.finite_toSet).image _).union (s.finite_toSet.image _)).union
    (s.finite_toSet.image _)
  let N := L ⊔ Submodule.span ℤ S
  have hN : Submodule.IsLattice ℚ N := Submodule.IsLattice.of_le_of_isLattice_of_fg ℚ
    (show L ≤ N from le_sup_left) ((show L.FG from Submodule.fg_span (finite_range c)).sup
      (Submodule.fg_span hS))
  have hm (y) (hy : y ∈ S) : (1 : Af) ⊗ₜ[ℚ] y ∈ completedIntegralLattice N :=
    subset_closure ⟨y,(show Submodule.span ℤ S ≤ N from le_sup_right) (Submodule.subset_span hy),rfl⟩
  have hle : completedIntegralLattice L ≤ completedIntegralLattice N := by
    apply closure_mono
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,(show L ≤ N from le_sup_left) hy,rfl⟩
  refine ⟨N,hN,fun x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs hx)
  let U := completedIntegralLattice N
  let H := U.prod (U.prod U)
  have hy' : frameExtension Af y ∈ H := ⟨hm _ (.inl (.inl ⟨y,hy,rfl⟩)),
    hm _ (.inl (.inr ⟨y,hy,rfl⟩)), hm _ (.inr ⟨y,hy,rfl⟩)⟩
  have hx' : x - frameExtension Af y ∈ H := ⟨hle hxy.1,hle hxy.2.1,hle hxy.2.2⟩
  change x ∈ H
  simpa using H.add_mem hx' hy'

variable {ι : Type*}

/-- Decay uniform in the index amounts to one common box and Schwartz bound. -/
theorem hasTestDecay_iff_frameBox (f : ι → Z → ℂ) : HasTestDecay f ↔
    ∃ L : Submodule ℤ B, Submodule.IsLattice ℚ L ∧ ∃ φ : SchwartzMap X ℂ,
      ∀ i x, ‖f i x‖ ≤ ‖frameBoxTest L φ x‖ := by
  constructor
  · intro h
    obtain ⟨K,φ,hK,hs,hm⟩ := HasSplitDecay.majorant h
    obtain ⟨L,hL,hl⟩ := exists_frameBox_cover hK
    refine ⟨L,hL,φ,fun i x => ?_⟩
    by_cases hx : f i x = 0
    · simp [hx]
    rw [frameBoxTest, indicator_of_mem (show x ∈ Prod.snd ⁻¹' frameBox L from hl (hs (i,x) hx))]
    exact hm (i,x)
  rintro ⟨L,hL,φ,hφ⟩
  refine ⟨⟨frameBox L,(frameBox_compact_open L).1,?_⟩,?_⟩
  · rintro ⟨i,x⟩ hx
    by_contra hn
    have h := hφ i x
    rw [frameBoxTest, indicator_of_notMem (show x ∉ Prod.snd ⁻¹' frameBox L from hn),norm_zero] at h
    exact (norm_pos_iff.mpr hx).not_ge h
  intro k
  obtain ⟨C,hC⟩ := RankinSelbergGlobal.EqualAnalytic.SchwartzMap.exists_one_add_pow_mul_le φ k
  refine ⟨C,?_⟩
  rintro ⟨i,x⟩
  refine le_trans (mul_le_mul_of_nonneg_left ((hφ i x).trans ?_) (by positivity)) (hC x.1)
  unfold frameBoxTest
  rw [indicator]
  split <;> simp

theorem frameHaar_hasSplitMajorants : HasSplitMajorants (frameHaar b) := by
  intro K hK φ
  obtain ⟨L,hL,hl⟩ := exists_frameBox_cover hK
  have hc := continuous_frameBoxTest L φ
  have ht := isFrameRowTest_of_box b _ hc ⟨hc.measurable,L,hL,φ,fun _ => le_rfl⟩
  refine ⟨_,ht.2.1.norm,fun z => ⟨norm_nonneg _,fun hz => ?_⟩⟩
  rw [frameBoxTest, indicator_of_mem (show z ∈ Prod.snd ⁻¹' frameBox L from hl hz)]
  exact le_rfl

omit [Module.Finite ℚ B] in
theorem adelicFramePairing_swap (x y : Z) : P x y = P y x := by
  unfold adelicFramePairing
  rw [frameTracePolar_swap, frameTracePolar_swap (σ.baseChange Af)]

private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance
private local instance : MeasurableAdd₂ Z := ⟨continuous_add.measurable⟩
private local instance : (frameHaar b).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
private local instance : (frameHaar b).IsNegInvariant :=
  IsAddHaarMeasure.isNegInvariant_of_regular _

theorem measurable_framePairing : Measurable fun p : Z × Z => (P p.1 p.2 : ℂ) :=
  (continuous_subtype_val.comp (continuous_adelicFramePairing σ a)).measurable

/-- A continuous box-dominated test with joint Wigner decay. -/
def IsFrameWignerTest (f : Z → ℂ) : Prop :=
  Continuous f ∧ IsFrameBoxDominated f ∧ HasWignerDecay μ₀ P (fun _ : Unit => f)

theorem IsFrameBoxDominated.decay {f : Z → ℂ} (h : IsFrameBoxDominated f) :
    HasTestDecay (fun _ : Unit => f) := by
  obtain ⟨-,L,hL,φ,hφ⟩ := h
  exact (hasTestDecay_iff_frameBox _).mpr ⟨L,hL,φ,fun _ => hφ⟩

variable [IsSimpleRing B]

theorem isFrameWignerTest_of_fourier (ha : IsUnit (a : B)) (f : Z → ℂ)
    (hc : Continuous f) (hf : IsFrameBoxDominated f) (hF : IsFrameBoxDominated (F f)) :
    IsFrameWignerTest b σ a f := by
  have ht := isFrameRowTest_of_box b _ hc hf
  have hT := isFrameRowTest_of_box b _ (continuous_frameFourier_of_integrable b σ a ht.2.1) hF
  exact ⟨hc,hf,hf.decay.wigner (frameHaar_hasSplitMajorants b)
    (adelicFramePairing_add_right σ a) (adelicFramePairing_swap σ a) (measurable_framePairing σ a)
    (fun _ => hf.1) (fun _ => ht.2.1) (fun _ => hF.1) (fun _ => hT.2.1)
    (fun _ => frameFourier_inversion b σ a ha f ht hT) hF.decay⟩

theorem isFrameWignerTest_box (ha : IsUnit (a : B)) (L : Submodule ℤ B) [Submodule.IsLattice ℚ L]
    (φ : SchwartzMap X ℂ) : IsFrameWignerTest b σ a (frameBoxTest L φ) := by
  obtain ⟨hc,_,hF⟩ := isFrameFourierBox b σ a L ha φ
  exact isFrameWignerTest_of_fourier b σ a ha _ hc ⟨hc.measurable,L,by infer_instance,φ,fun _ => le_rfl⟩ hF

variable {b σ a}

omit [IsSimpleRing B] in
theorem IsFrameWignerTest.row {f : Z → ℂ} (h : IsFrameWignerTest b σ a f) : IsFrameRowTest b f :=
  isFrameRowTest_of_box b _ h.1 h.2.1

private local instance : ContinuousSMul Af Bf := IsModuleTopology.toContinuousSMul Af Bf
private def halfFiniteFrame (x : Xf) : Xf := algebraMap ℚ Af (2 : ℚ)⁻¹ • x

omit [IsSimpleRing B] in
theorem HasWignerDecay.frame_transform {g : ι → Z → ℂ} (h : HasWignerDecay μ₀ P g)
    (hr : ∀ i, IsFrameRowTest b (g i)) : HasTestDecay (fun i => F (g i)) := by
  have hh (x : Xf) : halfFiniteFrame (x + x) = x := by
    rw [halfFiniteFrame, ← two_smul Af x, smul_smul, ← map_ofNat (algebraMap ℚ Af) 2,
      ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), map_one, one_smul]
  exact h.transform (frameHaar_hasSplitMajorants b) halfFiniteFrame (continuous_const_smul (algebraMap ℚ Af (2 : ℚ)⁻¹))
    hh (adelicFramePairing_add_right σ a) (adelicFramePairing_add_left σ a)
    (measurable_framePairing σ a) (fun i => (hr i).1.measurable) (fun i => (hr i).2.1)

omit [IsSimpleRing B] in
theorem IsFrameWignerTest.transform_bound {f : Z → ℂ} (h : IsFrameWignerTest b σ a f) :
    IsFrameBoxDominated (F f) := by
  obtain ⟨L,hL,φ,hφ⟩ := (hasTestDecay_iff_frameBox _).mp
    (h.2.2.frame_transform (fun _ => h.row))
  exact ⟨(continuous_frameFourier_of_integrable b σ a h.row.2.1).measurable,L,hL,φ,hφ ()⟩

theorem IsFrameWignerTest.fourier {f : Z → ℂ} (h : IsFrameWignerTest b σ a f) (ha : IsUnit (a : B)) :
    IsFrameWignerTest b σ a (F f) := by
  have hc := continuous_frameFourier_of_integrable b σ a h.row.2.1
  have hF := h.transform_bound
  have ht := isFrameRowTest_of_box b _ hc hF
  refine ⟨hc,hF,h.2.2.transport id _ (fun _ _ y => y) (fun _ x _ => -x) ?_ ?_ 1 le_rfl ?_⟩
  · intro _ x y
    rw [phaseWigner_fourier μ₀ P _ (adelicFramePairing_add_right σ a) (adelicFramePairing_swap σ a)
      (measurable_framePairing σ a) h.2.1.1 h.row.2.1 hF.1 ht.2.1
      (frameFourier_inversion b σ a ha _ h.row ht), norm_mul, Circle.norm_coe, one_mul]
  · intro K hK
    refine ⟨(fun t : Xf × Xf => (-t.2,t.1)) '' K,hK.image (by fun_prop),fun _ x y hxy => ⟨_,hxy,?_⟩⟩
    simp
  · intro _ x y
    simp [Prod.norm_def,max_comm]

end Langlands.Global.WeilSiegel
