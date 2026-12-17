import Langlands.Covering.KazhdanPatterson.KPTraceCoverProduct
import Langlands.Covering.CentralCoverSmoothRightTranslation

/-! # A closed invariant space of inputs for cuspidal smoothing -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
universe u v
open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set Topology
open scoped CategoryTheory.MonObj CompactlySupported InnerProductSpace
open Langlands.GroupScheme Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.Analysis

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts
open AdelicGroupPoints AdelicSubgroupPoints StandardConstantTerm StandardParabolicFamily

section Period
variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    [LocallyCompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    (dm : Measure A) [dm.IsHaarMeasure]
    (Δ : Subgroup A) (hΔ : IsClosed (Δ : Set A))
    [MeasurableSpace Δ] [BorelSpace Δ] (vol : Measure Δ) [SFinite vol]
    [vol.IsMulRightInvariant] [IsFiniteMeasureOnCompacts vol]
    [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)]
    {ν : Measure (LeftQuotient Δ)} [IsFiniteMeasureOnCompacts ν]
    (hν : IsCompatible Δ dm vol ν)
    {N : Type v} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    (j : N →* A) (Λ : Subgroup N) (hjΛ : ∀ δ : Λ, j δ ∈ Δ) (f : C_c(A, ℂ))
local notation "V" => Lp ℂ 2 ν
local notation "X" => LeftCosetSpace Λ
local notation "q" => LeftCosetSpace.mk Δ

include hΔ hν hjΛ in
private theorem period_linear [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (hj : Continuous j) (τ : Measure X) [IsFiniteMeasure τ] (x : A) :
    ∃ L : V →ₗ[ℂ] ℂ, ∀ v, quotientConvolutionPeriod dm Δ j Λ f τ x v = L v := by
  obtain ⟨w,hw,he,-⟩ := quotientConvolutionKernel Δ hΔ vol dm ν hν f
  let p (v : V) (r : X) := ∫ a, f a * v (q (j (Quotient.out r) * x * a)) ∂dm
  have hp (v : V) (r : X) : p v r = inner ℂ (w (j (Quotient.out r) * x)) v := (he _ v).2.symm
  have hc (v : V) : Continuous (p v) := by
    rw [← (LeftCosetSpace.isOpenQuotientMap_mk Λ).continuous_comp_iff]
    have hm : p v ∘ LeftCosetSpace.mk Λ = fun t => inner ℂ (w (j t * x)) v := by
      funext t
      rw [(he _ v).2]
      dsimp only [Function.comp_apply,p]
      apply integral_congr_ae
      refine Eventually.of_forall fun a => ?_
      simp only [mul_assoc]
      exact congrArg (fun z => f a * v z)
        (congrArg (periodOrbitMap Δ Λ j hjΛ (x * a)) (Quotient.out_eq (LeftCosetSpace.mk Λ t)))
    rw [hm]
    exact (hw.comp (hj.mul_const x)).inner continuous_const
  have hi (v : V) : Integrable (p v) τ :=
    (hc v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨{ toFun := fun v => ∫ r, p v r ∂τ
            map_add' := ?_
            map_smul' := ?_ }, fun _ => rfl⟩
  · intro u v
    rw [← integral_add (hi u) (hi v)]
    simp only [hp,inner_add_right]
  · intro c v
    simp only [hp,inner_smul_right,integral_const_mul,RingHom.id_apply,smul_eq_mul]
end Period

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {P : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts P π σ)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "Idx" => StandardIndex F G P.i P.ν
local notation "U[" J "]" => standardUnipotent P.i P.ν (Subtype.val J)
local notation "N[" J "]" => adelicPoints F G U[J]
local notation "Γ[" J "]" => AdelicSubgroupPoints.rationalSubgroup F G U[J]
local notation "X[" J "]" => AdelicSubgroupPoints.RationalQuotient F G U[J]
local notation "dg" => coverHaarMeasure hπ

variable (Δ : Subgroup E) (hΔ : IsClosed (Δ : Set E)) (hσ : σ.range ≤ Δ)
  [MeasurableSpace Δ] [BorelSpace Δ] (vol : Measure Δ) [SFinite vol]
  [vol.IsMulRightInvariant] [IsFiniteMeasureOnCompacts vol]
  [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)]
  {ν : Measure (LeftQuotient Δ)} [IsFiniteMeasure ν]
  (hν : IsCompatible Δ (coverHaarMeasure hπ) vol ν)
local notation "V" => Lp ℂ 2 ν
local notation "S" => quotientCoverSmoothing hπ Δ

include hΔ hσ hν in
private theorem constantTerm_linear {k : E → ℂ} (hk : IsCoverTestFunction π k) (J : Idx) (x : E) :
    ∃ L : V →ₗ[ℂ] ℂ, ∀ v, j.constantTerm J (S k v) x = L v := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := hπ.secondCountableTopology
  let := isHaarMeasure_coverHaarMeasure hπ
  let : IsClosed (N[J] : Set (AdelicGroupPoints F G)) :=
    isClosed_adelicPoints_standardUnipotent F G P.i P.ν (Subtype.val J)
  let : CompactSpace X[J] := compactSpace_standardUnipotent F G P.i P.ν
    P.connectedReductive P.maximalSplit P.generic J.1 J.2
  let : BorelSpace X[J] := rationalQuotientBorelSpace F G U[J]
  let τ := normalizedRationalQuotientHaarMeasure F G U[J]
  let : IsProbabilityMeasure τ := normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U[J]
  have hj (δ : Γ[J]) : j.lift J δ ∈ Δ := by
    have hδ : δ.val.val ∈ AdelicGroupPoints.rationalSubgroup F G := by
      obtain ⟨r,hr⟩ := δ.2
      exact ⟨r.val,congrArg Subtype.val hr⟩
    exact hσ ⟨_,((j.isLift J).rational δ.val hδ).symm⟩
  exact period_linear dg Δ hΔ vol hν (j.lift J) Γ[J] hj ⟨⟨k,hk.1.1⟩,hk.2.1⟩
    (j.isLift J).continuous τ x

/-- Inputs whose smoothings by all cover tests have vanishing proper constant terms. -/
def cuspidalSmoothingSpace (hΔ : IsClosed (Δ : Set E)) (hσ : σ.range ≤ Δ)
    (hν : IsCompatible Δ (coverHaarMeasure hπ) vol ν) : Submodule ℂ V where
  carrier := {v | ∀ k, IsCoverTestFunction π k → j.IsCuspidalAlong P.top (S k v)}
  zero_mem' := by
    intro k hk J _
    funext x
    obtain ⟨L,hL⟩ := j.constantTerm_linear hπ Δ hΔ hσ vol hν hk J x
    exact (hL 0).trans (map_zero L)
  add_mem' := by
    intro v w hv hw k hk J hJ
    funext x
    obtain ⟨L,hL⟩ := j.constantTerm_linear hπ Δ hΔ hσ vol hν hk J x
    rw [hL,map_add,← hL,← hL,hv k hk J hJ,hw k hk J hJ,Pi.zero_apply,zero_add]
  smul_mem' := by
    intro c v hv k hk J hJ
    funext x
    obtain ⟨L,hL⟩ := j.constantTerm_linear hπ Δ hΔ hσ vol hν hk J x
    rw [hL,map_smul,← hL,hv k hk J hJ,Pi.zero_apply,smul_zero]

local notation "M" => j.cuspidalSmoothingSpace hπ Δ vol hΔ hσ hν
include hΔ hσ hν in
theorem cuspidalSmoothingSpace_closed : IsClosed (M : Set V) := by
  change IsClosed {v : V | ∀ k, IsCoverTestFunction π k → j.IsCuspidalAlong P.top (S k v)}
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun hk =>
    j.isClosed_isCuspidalAlong_smoothing hπ Δ hΔ hσ vol hν hk

open Langlands.Hecke Langlands.Automorphic.GroupSchemeFunctions
local notation "R" => quotientRightRegular Δ ν hν.right_invariant

include hΔ hσ hν in
theorem cuspidalSmoothingSpace_invariant [ν.IsOpenPosMeasure] [Measure.IsMulRightInvariant dg]
    (b : E) (v : V) (hv : v ∈ M) : R b v ∈ M := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := hπ.secondCountableTopology
  let := isHaarMeasure_coverHaarMeasure hπ
  intro f hf
  let g (a : E) := f (a * b⁻¹)
  have hg : IsCoverTestFunction π g := by
    obtain ⟨L,hL,hfL⟩ := hf.2.2
    refine ⟨hf.1.rightTranslate hπ b⁻¹,hf.2.1.comp_homeomorph (Homeomorph.mulRight b⁻¹),
      L,hL,fun y hy a => ?_⟩
    exact (congrArg f (mul_assoc y a b⁻¹)).trans (hfL y hy _)
  have he : (∫ a, f a • R a (R b v) ∂dg) = ∫ a, g a • R a v ∂dg := by
    rw [← integral_mul_right_eq_self (fun a => g a • R a v) b]
    simp only [g,mul_inv_cancel_right,map_mul]
    rfl
  have hs : S f (R b v) = S g v := by
    funext x
    exact quotientConvolution_congr dg Δ hΔ vol hν ⟨⟨f,hf.1.1⟩,hf.2.1⟩
      ⟨⟨g,hg.1.1⟩,hg.2.1⟩ (R b v) v he x
  rw [hs]
  exact hv g hg

include hΔ hσ hν in
/-- Smoothing by a test with vanishing translated radical integrals lands
in the space, since further smoothing preserves that vanishing. -/
theorem integral_mem_cuspidalSmoothingSpace [ν.IsOpenPosMeasure] [Measure.IsMulRightInvariant dg]
    {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom) (hc : AdelicDifferentialCommutator F G hs)
    {g : E → ℂ} (hg : IsCoverTestFunction π g) (hz : j.HasZeroRadicalIntegrals g) (v : V) :
    (∫ a, g a • R a v ∂dg) ∈ M := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := hπ.secondCountableTopology
  let := isHaarMeasure_coverHaarMeasure hπ
  intro f hf
  let hn := norm_quotientRightRegular_apply Δ ν hν.right_invariant
  let hm := aestronglyMeasurable_quotientRightRegular_apply Δ ν hν.right_invariant dg
  have hi : Integrable f dg := hf.1.1.integrable_of_hasCompactSupport hf.2.1
  have hj : Integrable g dg := hg.1.1.integrable_of_hasCompactSupport hg.2.1
  obtain ⟨_,he⟩ := integratedActionConvolution E V dg R hn hm f g hi hj
  let c := convolutionIntegral dg f g
  have ht : IsCoverTestFunction π c := isCoverTestFunction_convolutionIntegral hπ hs hc hf hg
  have heq : S f (∫ a, g a • R a v ∂dg) = S c v := by
    funext x
    exact quotientConvolution_congr dg Δ hΔ vol hν ⟨⟨f,hf.1.1⟩,hf.2.1⟩
      ⟨⟨c,ht.1.1⟩,ht.2.1⟩ _ v (congrArg (fun T : V →L[ℂ] V => T v) he.symm) x
  rw [heq]
  exact j.isCuspidalAlong_smoothing hπ Δ hΔ hσ vol hν ht (hz.convolution hπ hf hg) v

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
