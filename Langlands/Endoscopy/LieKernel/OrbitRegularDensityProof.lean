import Langlands.Endoscopy.LieKernel.OrbitDensityReduction
import Langlands.Endoscopy.LieKernel.OrbitAveraging
import Langlands.Endoscopy.LieKernel.RegularLocal
import Langlands.HarmonicAnalysis.RowTensorDecompositionProof

/-! # The Fourier transform of a regular orbital integral on the regular set -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.OrbitRegularDensityProof

open HarmonicAnalysis MeasureTheory Filter Set _root_.Topology

section Gluing

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]

/-- Agreement on tests near one point determines the value of a locally constant
density at that point. No integrability assumption elsewhere is needed. -/
theorem unique_at {z : X} {a b : X → ℂ} (ha : ∀ᶠ y in 𝓝 z, a y = a z)
    (hb : ∀ᶠ y in 𝓝 z, b y = b z) {U : Set X} (hU : U ∈ 𝓝 z)
    (he : ∀ f : SchwartzBruhat X, Function.support f.val ⊆ U →
      (∫ y, f.val y * a y ∂μ) = ∫ y, f.val y * b y ∂μ) : a z = b z := by
  obtain ⟨S, hSc, hSo, hz, hS⟩ := exists_compact_clopen (inter_mem hU (ha.and hb))
  let f := Hecke.TestFunction.characteristic hSo hSc
  have hf : Function.support f.val = S := Hecke.TestFunction.support_characteristic hSo hSc
  have hc : ∀ d : X → ℂ, (∀ y ∈ S, d y = d z) →
      (∫ y, f.val y * d y ∂μ) = μ.real S • d z := by
    intro d hd
    rw [← integral_indicator_const _ hSo.isOpen.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change S.indicator (fun _ => (1 : ℂ)) y * d y = _
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, indicator_of_mem hy, one_mul, hd y hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
  have hp : μ.real S ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos (hSo.isOpen.measure_pos μ ⟨z, hz⟩).ne' hSc.measure_lt_top.ne).ne'
  have hk := he f (by rw [hf]; exact hS.trans inter_subset_left)
  rw [hc a (fun _ h => (hS h).2.1), hc b (fun _ h => (hS h).2.2)] at hk
  exact smul_right_injective ℂ hp hk

/-- Local densities on compact open subsets of `R` determine a density on `R`.
Each test is covered by taking its own compact open support. -/
theorem glue (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (T : SchwartzBruhat X → ℂ) {R : Set X} (hR : IsOpen R)
    (hlocal : ∀ L : Set X, IsCompact L → L ⊆ R → ∃ d : X → ℂ, IsLocallyConstant d ∧
      ∀ f : SchwartzBruhat X, Function.support f.val ⊆ L → T f = ∫ z, f.val z * d z ∂μ) :
    ∃ θ : X → ℂ, (∀ z ∉ R, θ z = 0) ∧ (∀ z ∈ R, ∀ᶠ y in 𝓝 z, θ y = θ z) ∧
      ∀ f : SchwartzBruhat X, Function.support f.val ⊆ R → T f = ∫ z, f.val z * θ z ∂μ := by
  classical
  have hpoint : ∀ z ∈ R, ∃ (U : Set X) (d : X → ℂ), U ∈ 𝓝 z ∧ IsLocallyConstant d ∧
      ∀ f : SchwartzBruhat X, Function.support f.val ⊆ U → T f = ∫ y, f.val y * d y ∂μ := by
    intro z hz
    obtain ⟨U, hUc, hUo, hUz, hUR⟩ := exists_compact_clopen (hR.mem_nhds hz)
    obtain ⟨d, hd, hr⟩ := hlocal U hUc hUR
    exact ⟨U, d, hUo.isOpen.mem_nhds hUz, hd, hr⟩
  choose! U d hU hd hrep using hpoint
  let θ : X → ℂ := fun z => if z ∈ R then d z z else 0
  have he : ∀ L : Set X, IsOpen L → L ⊆ R → ∀ a : X → ℂ, IsLocallyConstant a →
      (∀ f : SchwartzBruhat X, Function.support f.val ⊆ L → T f = ∫ y, f.val y * a y ∂μ) →
        ∀ z ∈ L, θ z = a z := by
    intro L hLo hLR a ha hrep' z hz
    have h := hLR hz
    rw [show θ z = d z z from ite_eq_left h]
    refine unique_at (μ := μ) ((hd z h).eventually_eq z) (ha.eventually_eq z)
      (inter_mem (hU z h) (hLo.mem_nhds hz)) fun f hf => ?_
    exact (hrep z h f (hf.trans inter_subset_left)).symm.trans
      (hrep' f (hf.trans inter_subset_right))
  refine ⟨θ, fun z hz => ite_eq_right hz, ?_, ?_⟩
  · intro z hz
    obtain ⟨L, hLc, hLo, hzL, hLR⟩ := exists_compact_clopen (hR.mem_nhds hz)
    obtain ⟨a, ha, hr⟩ := hlocal L hLc hLR
    have h := he L hLo.isOpen hLR a ha hr
    filter_upwards [hLo.isOpen.mem_nhds hzL, ha.eventually_eq z] with y hy hya
    rw [h y hy, h z hzL, hya]
  · intro f hf
    obtain ⟨a, ha, hr⟩ := hlocal _ (Hecke.TestFunction.isCompact_support f) hf
    have h := he _ (Hecke.TestFunction.isClopen_support f).isOpen hf a ha hr
    rw [hr f Subset.rfl]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change f.val z * a z = f.val z * θ z
    by_cases hz : f.val z = 0
    · rw [hz, zero_mul, zero_mul]
    · rw [h z hz]

end Gluing

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology OrbitAveraging
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F}

/-- Transport any representative on the regular set by a rational adjoint action.
Equivariance of Fourier transformation and invariance of both measures give another
representative of the same distribution. -/
theorem transport (P : Kernel G ψ) {x : Space G} (hx : Regular G x) {θ : Space G → ℂ}
    (hrep : ∀ f : SchwartzBruhat (Space G), Function.support f.val ⊆ {z | Regular G z} →
      P.J x (P.hat f) = ∫ z, f.val z * θ z ∂P.dx)
    (g : rationalPoints G) (f : SchwartzBruhat (Space G))
    (hf : Function.support f.val ⊆ {z | Regular G z}) :
    P.J x (P.hat f) = ∫ z, f.val z * θ (g • z) ∂P.dx := by
  have : ContinuousSMul (rationalPoints G) (Space G) := adjoint_continuous G
  obtain ⟨hmap, he⟩ := (FourierProof.testFourier G ψ P).2.2.2.2.1 g
  obtain ⟨b, hb, hbhat⟩ := he f
  have hbr : Function.support b.val ⊆ {z | Regular G z} := by
    intro z hz
    have h : Regular G (g⁻¹ • z) := hf (show f.val (g⁻¹ • z) ≠ 0 by rw [← hb]; exact hz)
    exact (regular_smul_iff g⁻¹ z).mp h
  have hJ : P.J x (P.hat b) = P.J x (P.hat f) := by
    rw [J_eq P hx, J_eq P hx]
    simp_rw [hbhat]
    rw [orbit_invariant P hx (P.hat f).val g⁻¹]
  have hm : MeasurePreserving (fun z : Space G => g • z) P.dx P.dx :=
    ⟨(continuous_const_smul g).measurable, hmap⟩
  rw [← hJ, hrep b hbr, ← hm.integral_comp
    (Homeomorph.smul g : Space G ≃ₜ Space G).toMeasurableEquiv.measurableEmbedding
    (fun z => b.val z * θ z)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change b.val (g • z) * θ (g • z) = f.val z * θ (g • z)
  rw [hb, inv_smul_smul]

set_option maxHeartbeats 800000 in
/-- The regular part of the Fourier transform of one normalized regular orbital
integral. The proof uses only the quotient measure at this orbit. -/
theorem orbitRegularDensity : OrbitRegularDensityStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG ψ P _ x hx
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := t2Space_of_finiteDimensional F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  have : NonarchimedeanAddGroup (Space G) :=
    { toIsTopologicalAddGroup := inferInstance
      is_nonarchimedean := fun U hU => by
        obtain ⟨L, -, hLo, hLU⟩ := CompactOpenExhaustion.exists_subset U hU
        exact ⟨⟨L, hLo⟩, hLU⟩ }
  have : TotallySeparatedSpace (Space G) := NonarchimedeanAddGroup.instTotallySeparated
  have : TotallyDisconnectedSpace (Space G) :=
    TotallySeparatedSpace.totallyDisconnectedSpace (Space G)
  have : P.dx.IsAddHaarMeasure := (FourierProof.testFourier G ψ P).1
  have : ContinuousSMul (rationalPoints G) (Space G) := adjoint_continuous G
  have hR := RegularLocal.isOpen_regular hG
  obtain ⟨θ, h0, hl, hr⟩ := glue P.dx (fun f => P.J x (P.hat f)) hR
    (fun L hL hLR => compact_density hG P hx hL (fun _ hz => hLR hz))
  refine ⟨θ, h0, hl, fun g z => ?_, hr⟩
  by_cases hz : Regular G z
  · have hc : ∀ᶠ y in 𝓝 z, θ (g • y) = θ (g • z) :=
      ((continuous_const_smul g).tendsto z).eventually (hl _ (regular_smul g hz))
    exact unique_at («μ» := P.dx) (a := fun y => θ (g • y)) hc (hl z hz) (hR.mem_nhds hz)
      (fun f hf => (transport P hx hr g f hf).symm.trans (hr f hf))
  · exact (h0 _ (mt (regular_smul_iff g z).mp hz)).trans (h0 z hz).symm

end Langlands.Endoscopy.LieKernel.OrbitRegularDensityProof
