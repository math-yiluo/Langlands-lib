import Langlands.Analysis.DistributionFamilyIntegral
import Langlands.Analysis.FixedSupportTestFamily
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.GlobalCharacterTraceClass
import Langlands.Representation.RealReductive.LeviWeylDiscriminant
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Langlands.Representation.RealReductive.ParabolicLeviSliceCoordinates
import Langlands.Representation.RealReductive.ParabolicNilradicalExpChart

/-! # Smooth Levi tests in the compact picture -/

noncomputable section

open Function Langlands.Analysis Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set
  Topology
open scoped CompactlySupported ContDiff Manifold Pointwise

set_option autoImplicit false
set_option Elab.async false

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

open private contMDiff_from_realization from
  Langlands.Representation.RealReductive.GlobalCharacterTraceClass

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "M" => P.zeroLeviSubgroup
local notation "S" => P.splitPartSlice
local notation "N" => P.nilradicalSubgroup
local notation "K" => R.maximalCompact
local notation "V" => S × N
local notation "eK" => R.maximalCompactZeroGroupEquiv

private def leviTestCoordinates : M × V ≃ₜ P.inducingSlice :=
  (Homeomorph.prodAssoc M S N).symm.trans
    ((P.leviSliceCoordinates.toHomeomorph.prodCongr (Homeomorph.refl N)).trans
      P.inducingSliceHomeomorph)

private def leviTestExponential (ν : P.ComplexDual) (p : V) : ℂ :=
  Complex.exp (ν p.1.val.toAdd + (P.rho p.1.val.toAdd : ℂ))

private theorem continuous_leviTestExponential (ν : P.ComplexDual) :
    Continuous (P.leviTestExponential ν) := by
  have h : Continuous (fun p : V => p.1.val.toAdd) :=
    (continuous_subtype_val (p := (· ∈ P.splitPartSlice))).comp continuous_fst
  have hν : Continuous (fun H : P.splitPart => ν H) :=
    (ν : P.splitPart →ₗ[ℝ] ℂ).continuous_of_finiteDimensional
  exact Complex.continuous_exp.comp ((hν.comp h).add
    (Complex.continuous_ofReal.comp (P.rho.continuous_of_finiteDimensional.comp h)))

/-- The scalar test coefficient before integration in the split and nilradical
coordinates of the compact-picture kernel. -/
def inducedLeviTestCoefficient (ν : P.ComplexDual) (w : C_c(R.zeroGroup, ℂ))
    (k k' : K) (m : M) (p : V) : ℂ :=
  w ((eK k : R.zeroGroup) * (P.leviTestCoordinates (m, p) : R.zeroGroup) *
    (eK k' : R.zeroGroup)⁻¹) * P.leviTestExponential ν p

theorem continuous_inducedLeviTestCoefficient (ν : P.ComplexDual) (w : C_c(R.zeroGroup, ℂ)) :
    Continuous (fun p : ((K × K) × M) × V =>
      P.inducedLeviTestCoefficient ν w p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let e (k : K) : R.zeroGroup := eK k
  let q (x : M × V) : R.zeroGroup := P.leviTestCoordinates x
  have he : Continuous e := continuous_subtype_val.comp (eK).continuous
  have hq : Continuous q := continuous_subtype_val.comp P.leviTestCoordinates.continuous
  exact (w.continuous.comp (((he.comp continuous_fst.fst.fst).mul
    (hq.comp (continuous_fst.snd.prodMk continuous_snd))).mul
      (he.comp continuous_fst.fst.snd).inv)).mul
    ((P.continuous_leviTestExponential ν).comp continuous_snd)

/-- All the coefficients have common compact support in the Levi and remaining
integration coordinates as the two compact arguments vary. -/
theorem exists_uniform_compact_inducedLeviTestCoefficient (ν : P.ComplexDual)
    (w : C_c(R.zeroGroup, ℂ)) :
    ∃ U : Set M, ∃ Y : Set V, IsCompact U ∧ IsCompact Y ∧
      ∀ (k k' : K) (m : M) (p : V), m ∉ U ∨ p ∉ Y →
        P.inducedLeviTestCoefficient ν w k k' m p = 0 := by
  let e (k : K) : R.zeroGroup := eK k
  let q (x : M × V) : R.zeroGroup := P.leviTestCoordinates x
  have hK : IsCompact (range e) :=
    isCompact_range (continuous_subtype_val.comp (eK).continuous)
  have hq : IsClosedEmbedding q :=
    P.isClosed_inducingSlice.isClosedEmbedding_subtypeVal.comp
      P.leviTestCoordinates.isClosedEmbedding
  let T := q ⁻¹' (range e * tsupport w * range e)
  have hT : IsCompact T := hq.isCompact_preimage ((hK.mul w.hasCompactSupport).mul hK)
  refine ⟨Prod.fst '' T, Prod.snd '' T, hT.image continuous_fst, hT.image continuous_snd, ?_⟩
  intro k k' m p hp
  suffices w (e k * q (m, p) * (e k')⁻¹) = 0 by
    change w (e k * q (m, p) * (e k')⁻¹) * _ = 0
    rw [this, zero_mul]
  by_contra hn
  have ht : (m, p) ∈ T := by
    change q (m, p) ∈ range e * tsupport w * range e
    have hInv : e k⁻¹ = (e k)⁻¹ := by
      dsimp only [e]
      rw [map_inv, Subgroup.coe_inv]
    have heq : e k⁻¹ * (e k * q (m, p) * (e k')⁻¹) * e k' = q (m, p) := by
      rw [hInv]
      group
    rw [← heq]
    exact Set.mul_mem_mul (Set.mul_mem_mul ⟨k⁻¹, rfl⟩ (subset_tsupport w hn)) ⟨k', rfl⟩
  exact hp.elim (fun h => h ⟨(m, p), ht, rfl⟩) (fun h => h ⟨(m, p), ht, rfl⟩)

section Integral

variable [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μA : Measure P.splitPartSlice) (μN : Measure P.nilradicalSubgroup)
  [IsFiniteMeasureOnCompacts μA] [IsFiniteMeasureOnCompacts μN]

private theorem continuous_inducedLeviTestIntegral (ν : P.ComplexDual) (w : C_c(R.zeroGroup, ℂ)) :
    Continuous (fun q : (K × K) × M =>
      ∫ p : V, P.inducedLeviTestCoefficient ν w q.1.1 q.1.2 q.2 p ∂(μA.prod μN)) := by
  let := R.t2Space
  let := R.secondCountableTopology
  let := P.secondCountableTopology_splitPartSlice
  let : SecondCountableTopology N := P.nilradicalExpHomeomorph.symm.secondCountableTopology
  obtain ⟨_, Y, _, hY, h0⟩ := P.exists_uniform_compact_inducedLeviTestCoefficient ν w
  apply continuousOn_univ.mp
  exact continuousOn_integral_of_compact_support (μ := μA.prod μN) hY
    (P.continuous_inducedLeviTestCoefficient ν w).continuousOn
    (fun q p _ hp => h0 q.1.1 q.1.2 q.2 p (Or.inr hp))

/-- Integrating the split and nilradical coordinates at fixed compact arguments
gives a compactly supported test function on the zero Levi subgroup. -/
def inducedLeviTest (ν : P.ComplexDual) (w : C_c(R.zeroGroup, ℂ)) (k k' : K) : C_c(M, ℂ) where
  toFun := fun m => ∫ p : V, P.inducedLeviTestCoefficient ν w k k' m p ∂(μA.prod μN)
  continuous_toFun := by
    have h : Continuous (fun m : M => ((k, k'), m)) :=
      continuous_const.prodMk continuous_id
    exact (P.continuous_inducedLeviTestIntegral μA μN ν w).comp' h
  hasCompactSupport' := by
    obtain ⟨U, _, hU, _, h0⟩ := P.exists_uniform_compact_inducedLeviTestCoefficient ν w
    apply HasCompactSupport.intro hU
    intro m hm
    simp only [h0 k k' m _ (Or.inl hm), integral_zero]

@[simp] theorem inducedLeviTest_apply (ν : P.ComplexDual) (w : C_c(R.zeroGroup, ℂ))
    (k k' : K) (m : M) :
    P.inducedLeviTest μA μN ν w k k' m =
      ∫ p, P.inducedLeviTestCoefficient ν w k k' m p ∂(μA.prod μN) := rfl

theorem continuous_inducedLeviTest_apply (ν : P.ComplexDual) (w : C_c(R.zeroGroup, ℂ)) :
    Continuous (fun q : (K × K) × M => P.inducedLeviTest μA μN ν w q.1.1 q.1.2 q.2) :=
  P.continuous_inducedLeviTestIntegral μA μN ν w

theorem exists_compact_support_inducedLeviTest (ν : P.ComplexDual) (w : C_c(R.zeroGroup, ℂ)) :
    ∃ U : Set M, IsCompact U ∧ ∀ k k' : K, tsupport (P.inducedLeviTest μA μN ν w k k') ⊆ U := by
  let := R.t2Space
  obtain ⟨U, _, hU, _, h0⟩ := P.exists_uniform_compact_inducedLeviTestCoefficient ν w
  refine ⟨U, hU, fun k k' => closure_minimal ?_ hU.isClosed⟩
  intro m hm
  by_contra h
  exact hm (by simp only [inducedLeviTest_apply, h0 k k' m _ (Or.inl h), integral_zero])

end Integral

section Smooth

local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
local instance : ChartedSpace P.zeroLevi.lieAlgebra M := P.zeroLevi.expChartedSpace

private theorem contMDiff_exp_in_ambient {H : Type w} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (S' : RealReductiveGroup A H) (j : H → G)
    (hj : ∀ x, R.toUnits (j x) = S'.toUnits x) :
    ContMDiff 𝓘(ℝ, S'.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ (j ∘ S'.exp) := by
  apply (contMDiff_from_realization R (E := S'.lieAlgebra) (p := j ∘ S'.exp))
  simp_rw [comp_apply, hj, S'.coe_toUnits_exp]
  exact ((contDiff_exp A).comp S'.lieAlgebra.toSubmodule.subtypeL.contDiff).contMDiff

set_option maxHeartbeats 600000 in
private theorem contMDiff_integral_zeroLevi_translates
    {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (τ : Measure X) [IsFiniteMeasureOnCompacts τ]
    {f : G → ℂ} (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)
    {l r : X → G} {a : X → ℂ} (hl : Continuous l) (hr : Continuous r) (ha : Continuous a)
    {Y : Set X} (hY : IsCompact Y)
    (h0 : ∀ p ∉ Y, ∀ m : M, f (l p * (m : G) * r p) * a p = 0) :
    ContMDiff 𝓘(ℝ, P.zeroLevi.lieAlgebra) 𝓘(ℝ, ℂ) ∞
      (fun m : M => ∫ p, f (l p * (m : G) * r p) * a p ∂τ) := by
  intro m₀
  apply P.zeroLevi.contMDiffAt_iff_contDiffAt_mul_exp.mpr
  let E := P.zeroLevi.lieAlgebra
  let g (x : E) : G := (m₀ : G) * (P.zeroLevi.exp x : G)
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, R.lieAlgebra) ∞ g :=
    contMDiff_const.mul (contMDiff_exp_in_ambient (R := R) P.zeroLevi Subtype.val
      (fun m => (P.zeroLevi_toUnits_apply m).symm))
  let Φ (p : X) (x : E) : ℂ := f (l p * g x * r p) * a p
  have hΦ : SmoothCompactFamily Φ := by
    let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ :=
      ⟨by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact (contDiff_fst.mul contDiff_snd).contMDiff⟩
    refine ⟨fun p => ((hf.comp ((contMDiff_const.mul hg).mul contMDiff_const)).mul
      contMDiff_const).contDiff, ?_, ⟨Y, hY, fun p hp x => h0 p hp (m₀ * P.zeroLevi.exp x)⟩⟩
    intro i
    apply continuous_iff_continuousAt.mpr
    intro q
    let e := R.expChart (l q.1)
    let e' := R.expChart (r q.1)
    have he : l q.1 ∈ e.source := R.expChartedSpace.mem_chart_source _
    have he' : r q.1 ∈ e'.source := R.expChartedSpace.mem_chart_source _
    let D := ((R.lieAlgebra × R.lieAlgebra) × ℂ) × E
    let F (t : D) :=
      f ((l q.1 * R.exp t.1.1.1) * g t.2 * (r q.1 * R.exp t.1.1.2)) * t.1.2
    have hExp : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ R.exp :=
      contMDiff_exp_in_ambient (R := R) R id (fun _ => rfl)
    have hF : ContDiff ℝ ∞ F := by
      have h₁ : ContDiff ℝ ∞ (fun t : D => t.1.1.1) := contDiff_fst.fst.fst
      have h₂ : ContDiff ℝ ∞ (fun t : D => t.1.1.2) := contDiff_fst.fst.snd
      have h₃ : ContDiff ℝ ∞ (fun t : D => t.1.2) := contDiff_fst.snd
      have h₄ : ContDiff ℝ ∞ (fun t : D => t.2) := contDiff_snd
      exact ((hf.comp ((((contMDiff_const (c := l q.1)).mul
        (hExp.comp h₁.contMDiff)).mul (hg.comp h₄.contMDiff)).mul
        ((contMDiff_const (c := r q.1)).mul (hExp.comp h₂.contMDiff)))).mul h₃.contMDiff).contDiff
    have hcl : ContinuousAt (fun z : X × E => l z.1) q :=
      (hl.comp continuous_fst).continuousAt
    have hcr : ContinuousAt (fun z : X × E => r z.1) q :=
      (hr.comp continuous_fst).continuousAt
    have hce : ContinuousAt (fun z : X × E => e (l z.1)) q :=
      ContinuousAt.comp_of_eq (e.continuousAt he) hcl rfl
    have hce' : ContinuousAt (fun z : X × E => e' (r z.1)) q :=
      ContinuousAt.comp_of_eq (e'.continuousAt he') hcr rfl
    have hparam : ContinuousAt (fun z : X × E => (((e (l z.1), e' (r z.1)), a z.1), z.2)) q :=
      (((hce.prodMk hce').prodMk (ha.comp continuous_fst).continuousAt).prodMk
        continuous_snd.continuousAt)
    refine ((continuous_iteratedFDeriv_snd hF i).continuousAt.comp hparam).congr_of_eventuallyEq ?_
    filter_upwards [hcl.eventually (e.open_source.mem_nhds he),
      hcr.eventually (e'.open_source.mem_nhds he')] with p hp hp'
    have hLeft : l q.1 * R.exp (e (l p.1)) = l p.1 :=
      (R.expChart_symm_apply (l q.1) (e (l p.1))).symm.trans (e.left_inv hp)
    have hRight : r q.1 * R.exp (e' (r p.1)) = r p.1 :=
      (R.expChart_symm_apply (r q.1) (e' (r p.1))).symm.trans (e'.left_inv hp')
    simp only [Function.comp_apply, F, hLeft, hRight, Φ]
  exact (contDiff_integral_family (μ := τ) hΦ).contDiffAt

variable [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μA : Measure P.splitPartSlice) (μN : Measure P.nilradicalSubgroup)
  [IsFiniteMeasureOnCompacts μA] [IsFiniteMeasureOnCompacts μN]

/-- A smooth ambient test gives a smooth Levi test at every pair of compact
arguments, with no smoothness assumption on the inducing representation. -/
theorem inducedLeviTest_mem_testFunction (ν : P.ComplexDual) (w : C_c(R.zeroGroup, ℂ))
    {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ) (hw : ∀ g : R.zeroGroup, w g = f.val (g : G))
    (k k' : K) (χM : P.zeroLevi.splitComponent →* ℂˣ) :
    (P.inducedLeviTest μA μN ν w k k' : M → ℂ) ∈ TestFunction P.zeroLevi χM := by
  let := R.t2Space
  let := P.secondCountableTopology_splitPartSlice
  let : SecondCountableTopology N := P.nilradicalExpHomeomorph.symm.secondCountableTopology
  let r (p : V) : G := (P.splitPartExp p.1.val.toAdd : G) * (p.2 : G) * (k' : G)⁻¹
  have hH : Continuous (fun p : V => p.1.val.toAdd) :=
    (continuous_subtype_val (p := (· ∈ P.splitPartSlice))).comp continuous_fst
  have hr : Continuous r :=
    (((continuous_subtype_val.comp P.continuous_splitPartExp).comp hH).mul
      (continuous_subtype_val.comp continuous_snd)).mul continuous_const
  have he (m : M) (p : V) : P.inducedLeviTestCoefficient ν w k k' m p =
      f.val ((k : G) * (m : G) * r p) * P.leviTestExponential ν p := by
    rw [inducedLeviTestCoefficient, hw]
    change f.val (((k : G) * ((m : G) * (P.splitPartExp p.1.val.toAdd : G) * (p.2 : G))) *
      (k' : G)⁻¹) * P.leviTestExponential ν p = _
    simp only [r, mul_assoc]
  obtain ⟨_, Y, _, hY, h0⟩ := P.exists_uniform_compact_inducedLeviTestCoefficient ν w
  have hS (p : V) (hp : p ∉ Y) (m : M) :
      f.val ((k : G) * (m : G) * r p) * P.leviTestExponential ν p = 0 :=
    he m p ▸ h0 k k' m p (Or.inr hp)
  apply (P.zeroLevi.mem_testFunction_of_fullSlice P.zeroLevi_zeroGroup_eq_top
    P.zeroLevi_lieSplitComponent_eq_bot).mpr
  refine ⟨?_, (P.inducedLeviTest μA μN ν w k k').hasCompactSupport⟩
  change ContMDiff 𝓘(ℝ, P.zeroLevi.lieAlgebra) 𝓘(ℝ, ℂ) ∞
    (fun m : M => ∫ p : V, P.inducedLeviTestCoefficient ν w k k' m p ∂(μA.prod μN))
  simp only [he]
  exact P.contMDiff_integral_zeroLevi_translates (μA.prod μN) f.property.1 continuous_const
    hr (P.continuous_leviTestExponential ν) hY hS

end Smooth

end Langlands.RealReductive.ParabolicPair
