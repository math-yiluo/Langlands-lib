import Langlands.Covering.CentralCoverConvolutionScalar
import Langlands.TraceFormula.QuotientRightRegular
import Langlands.Representation.Unitary.IntegratedTranslationPointwiseProof

/-! # Weak central eigenspaces in the right regular representation -/

noncomputable section
universe u v
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped Classical CategoryTheory.MonObj InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Covering.CentralCover
open Langlands.GroupScheme Langlands.Global AdelicGroupPoints Langlands.Analysis
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local notation "Test" => {k : E → ℂ // IsCoverTestFunction π k}
local notation "μ" => coverHaarMeasure hπ
local notation "R" => coverRightConvolution hπ

open Langlands.QuotientIntegration Langlands.TraceFormula
variable (Γ : Subgroup E) [MeasurableSpace (LeftQuotient Γ)]
  (ν : Measure (LeftQuotient Γ)) (hr : ∀ g, MeasurePreserving (rightTranslate Γ g) ν ν)
  (horb : ∀ x, Continuous fun g => quotientRightRegular Γ ν hr g x)

local notation "Q" => LeftQuotient Γ
local notation "q" => leftQuotientMap Γ
local notation "L" => Lp ℂ 2 ν
local notation "T" => integratedCoverTest hπ (quotientRightRegular Γ ν hr)
  (norm_quotientRightRegular_apply Γ ν hr) horb
local notation "D" => derivativeTest hπ hs hc

/-- The joint eigenspace of central differential equations tested by convolution. -/
def quotientCentralEigenspace (a : AdelicEnvelopingCenter F G hs → ℂ) : Submodule ℂ L :=
  ⨅ Z, ⨅ k : Test, LinearMap.ker (T (D Z k) - a Z • T k).toLinearMap

local notation "W" => quotientCentralEigenspace hπ hs hc Γ ν hr horb

theorem mem_quotientCentralEigenspace (a : AdelicEnvelopingCenter F G hs → ℂ) (x : L) :
    x ∈ W a ↔ ∀ Z k, T (D Z k) x = a Z • T k x := by
  simp only [quotientCentralEigenspace,Submodule.mem_iInf,LinearMap.mem_ker]
  change (∀ Z k, T (D Z k) x - a Z • T k x = 0) ↔ _
  simp only [sub_eq_zero]

theorem isClosed_quotientCentralEigenspace (a : AdelicEnvelopingCenter F G hs → ℂ) :
    IsClosed (W a : Set L) := by
  simp only [quotientCentralEigenspace,Submodule.coe_iInf]
  exact isClosed_iInter fun Z => isClosed_iInter fun k => ContinuousLinearMap.isClosed_ker _

theorem exists_le_quotientCentralEigenspace (hG : IsConnectedReductive G)
    (X : Submodule ℂ L) (hX : IsClosed (X : Set L)) (hne : X ≠ ⊥)
    (hsX : ∀ g, ∀ x ∈ X, quotientRightRegular Γ ν hr g x ∈ X)
    (hi : ∀ Y : Submodule ℂ L, Y ≤ X → IsClosed (Y : Set L) →
      (∀ g, ∀ x ∈ Y, quotientRightRegular Γ ν hr g x ∈ Y) → Y = ⊥ ∨ Y = X) :
    ∃ a, X ≤ W a := by
  have hu (g : E) (x y : L) : inner ℂ (quotientRightRegular Γ ν hr g x)
      (quotientRightRegular Γ ν hr g y) = inner ℂ x y :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ (hr g)).inner_map_map x y
  choose a ha using fun Z => exists_integratedCoverTest_scalar hπ hs hc
    (quotientRightRegular Γ ν hr) (norm_quotientRightRegular_apply Γ ν hr) horb hG Z hu X
    hX hne hsX hi
  exact ⟨a,fun x hx => (mem_quotientCentralEigenspace _ _ _ _ _ _ _ _ _).mpr
    (fun Z k => ha Z k x hx)⟩

variable [BorelSpace (LeftQuotient Γ)] [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]

/-- Smooth representatives of weak eigenvectors satisfy the pointwise equations. -/
theorem coverEnvelopingValue_of_quotientCentralEigenspace (hG : IsConnectedReductive G)
    (a : AdelicEnvelopingCenter F G hs → ℂ) (x : L) (hx : x ∈ W a)
    (f : Q → ℂ) (hf : IsSmoothFunction π (f ∘ q)) (he : (x : Q → ℂ) =ᵐ[ν] f)
    (Z : AdelicEnvelopingCenter F G hs) : coverEnvelopingValue hc hf Z.val = a Z • (f ∘ q) := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := hπ.secondCountableTopology
  let := isHaarMeasure_coverHaarMeasure hπ
  have hfc := (leftQuotient_isOpenQuotientMap Γ).continuous_comp_iff.mp hf.1
  let act (y : Q) (g : E) := rightTranslate Γ g y
  have hact : Continuous (fun p : Q × E => act p.1 p.2) :=
    (continuous_rightTranslate_uncurry Γ).comp continuous_swap
  have hact' : Measurable (fun p : E × Q => act p.2 p.1) :=
    hact.measurable.comp measurable_swap
  have hmeas : MeasurableSet {p : E × Q | x (act p.2 p.1) = f (act p.2 p.1)} :=
    measurableSet_eq_fun ((Lp.stronglyMeasurable x).measurable.comp hact') (hfc.measurable.comp hact')
  have hae : ∀ᵐ y ∂ν, ∀ᵐ g ∂μ, x (act y g) = f (act y g) :=
    (Measure.ae_ae_comm (p := fun g y => x (act y g) = f (act y g)) hmeas).mp
      (ae_of_all _ fun g => (hr g).quasiMeasurePreserving.ae_eq_comp he)
  let S (k : Test) (y : Q) := ∫ g, k.val g * f (act y g) ∂μ
  have hS (k : Test) : Continuous (S k) := by
    apply (leftQuotient_isOpenQuotientMap Γ).continuous_comp_iff.mp
    obtain ⟨hsm,_⟩ := (coverRightConvolutionDifferentiation d hs hc hπ k.property
      hf.1.locallyIntegrable).2
    exact hsm.1
  have hrep (k : Test) : (T k x : Q → ℂ) =ᵐ[ν] S k := by
    have h := integratedTranslationPointwise _ ν E μ act hact.measurable hr
      (quotientRightRegular Γ ν hr) (norm_quotientRightRegular_apply Γ ν hr)
      (fun z => (horb z).aestronglyMeasurable) (quotientRightRegular_coeFn Γ ν hr)
      k.val (k.property.1.1.integrable_of_hasCompactSupport k.property.2.1) x
    refine h.2.trans ?_
    filter_upwards [hae] with y hy
    exact integral_congr_ae (hy.mono fun g hg => congrArg (k.val g * ·) hg)
  apply coverEnvelopingValue_of_derivativeTest hπ hs hc hG Z hf
  intro k
  have h : (T (D Z k) x : Q → ℂ) =ᵐ[ν] S (D Z k) := hrep _
  rw [(mem_quotientCentralEigenspace hπ hs hc Γ ν hr horb a x).mp hx Z k] at h
  have e : S (D Z k) = a Z • S k := by
    refine Measure.eq_of_ae_eq (show S (D Z k) =ᵐ[ν] a Z • S k from ?_) (hS _) (continuous_const.smul (hS _))
    filter_upwards [h,Lp.coeFn_smul (a Z) (T k x),hrep k] with y hy hs' hy'
    rw [← hy,hs',Pi.smul_apply,hy']; rfl
  exact congrArg (fun u : Q → ℂ => u ∘ q) e

end Langlands.Covering.CentralCover
