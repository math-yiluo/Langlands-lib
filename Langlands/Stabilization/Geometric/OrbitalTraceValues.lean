import Langlands.Stabilization.Geometric.TraceRepresentatives

/-! # Invariant and stable traces evaluated on orbital values -/

noncomputable section
set_option autoImplicit false
open Langlands.Global
open scoped Classical

universe u v w r s t

namespace Langlands.Stabilization.Geometric

section

variable {U A : Type*} [AddCommGroup U] [Module ℂ U]
    (S : Submodule ℂ U) (ℓ : A → U →ₗ[ℂ] ℂ) (T : U →ₗ[ℂ] ℂ)

/-- Use a linear section over the image of evaluation on `S` and extend
linearly. Values outside the image are unspecified. -/
def basisTrace : (A → ℂ) →ₗ[ℂ] ℂ :=
  let p := (LinearMap.pi ℓ).domRestrict S
  let i := (p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict).choose
  ((T.domRestrict S).comp i).exists_extend.choose

/-- The expansion on representatives determines the trace on their image,
independently of the chosen section and extension. -/
theorem basisTrace_apply (c : A → ℂ)
    (h : ∀ g ∈ S, T g = ∑ᶠ x, c x * ℓ x g) (φ : A → ℂ)
    (hφ : ∃ g ∈ S, ∀ x, ℓ x g = φ x) :
    basisTrace S ℓ T φ = ∑ᶠ x, c x * φ x := by
  let p := (LinearMap.pi ℓ).domRestrict S
  let i := (p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict).choose
  have hi : p.rangeRestrict.comp i = LinearMap.id :=
    (p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict).choose_spec
  have hmem : φ ∈ LinearMap.range p := by
    obtain ⟨g, hg, he⟩ := hφ
    exact ⟨⟨g, hg⟩, funext he⟩
  let y : LinearMap.range p := ⟨φ, hmem⟩
  have he : basisTrace S ℓ T φ = T (i y) :=
    DFunLike.congr_fun ((T.domRestrict S).comp i).exists_extend.choose_spec y
  have hy : p (i y) = φ := congrArg Subtype.val (DFunLike.congr_fun hi y)
  rw [he, h (i y) (i y).property]
  exact finsum_congr fun x => congrArg (c x * ·) (congrFun hy x)

end

open GeometricRange

variable {F : Type u} [Field F] [NumberField F]
    {A : CoefficientCase.{u,v,w,r} F} {I : Type*}

/-- The trace distribution and the data for its geometric expansion on
a family of product tests. -/
structure TraceExpansion (A : CoefficientCase.{u,v,w,r} F) (I : Type*) where
  trace : GeometricTrace A
  tests : I → TraceProducts.{u,u,t} ↥A.V A.T.space
  levis : OrbitalLevis A
  terms : GeometricLeviExpansion.{u,v,w,r,s} levis
  E : Type*
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  roots : Finset E
  space : levis.Index → Submodule ℝ E
  support : A.C.FormSupport orbital

namespace TraceExpansion

attribute [instance] TraceExpansion.norm TraceExpansion.inner TraceExpansion.finite

variable (Y : TraceExpansion A I)

def InvariantInput : Prop :=
  (∀ f, Y.trace.invariant f - A.C.invariantForm orbital f =
    ∑ᶠ j, Y.terms.ratio j * ∑ᶠ γ ∈ (Y.terms.inner j).Γ,
      (Y.levis.levi j).M.C.a γ * Y.terms.I j γ f) ∧
  ∀ j, ∀ γ ∈ (Y.terms.inner j).Γ,
    TraceProducts.Splits Y.tests Y.roots (Y.space j) (Y.terms.I j γ)

def StableInput (h : A.G.toMultipleGroup.IsQuasiSplit) : Prop :=
  (∀ f, Y.trace.residualDifference h f = Y.terms.stableSum f) ∧
  Y.terms.StableLocal ∧
  (∀ j δ, TraceProducts.Splits Y.tests Y.roots (Y.space j)
    (Y.terms.S j (.inr ⟨Y.terms.quasiSplit h j⟩) δ)) ∧
  A.C.Covers orbital Y.levis.ΓE Y.levis.ΔE ∧ Y.levis.OrbitalComparison ∧
  ∀ i, (Y.levis.levi i).RestrictionLaws

/-- Invariant trace on the orbital values of the two-place tests. -/
def hatInvariant : (A.D.Γ → ℂ) →ₗ[ℂ] ℂ :=
  basisTrace (TraceProducts.cuspidal Y.tests) A.D.invariant Y.trace.invariant

/-- Stable trace on the stable orbital values of the two-place tests. -/
def hatStable (h : A.G.toMultipleGroup.IsQuasiSplit) : (↥A.D.Δ → ℂ) →ₗ[ℂ] ℂ :=
  basisTrace (TraceProducts.cuspidal Y.tests) (fun δ : ↥A.D.Δ => A.D.endoscopic δ.val)
    (Y.trace.residual h)

variable (ho : GeometricExpansionStatement.{u,v,w,r})

include ho in
theorem hatInvariant_apply (hy : Y.InvariantInput) (φ : A.D.Γ → ℂ)
    (hφ : ∃ g ∈ TraceProducts.cuspidal Y.tests, ∀ γ, A.D.invariant γ g = φ γ) :
    Y.hatInvariant φ = ∑ᶠ γ, A.C.a γ * φ γ := by
  refine basisTrace_apply _ _ _ _ ?_ φ hφ
  intro f hf
  exact GeometricTrace.invariant_cuspidal Y.terms Y.trace f Y.tests Y.roots Y.space
    ho Y.support hf (hy.1 f) hy.2

include ho in
theorem hatStable_apply (h : A.G.toMultipleGroup.IsQuasiSplit)
    (hy : Y.StableInput h) (φ : ↥A.D.Δ → ℂ)
    (hφ : ∃ g ∈ TraceProducts.cuspidal Y.tests, ∀ δ : ↥A.D.Δ, A.D.endoscopic δ.val g = φ δ) :
    Y.hatStable h φ = ∑ᶠ δ, A.C.stable orbital h δ * φ δ := by
  refine basisTrace_apply _ _ _ _ ?_ φ hφ
  intro f hf
  obtain ⟨he, hl, hsp, hc, hg, hr⟩ := hy
  exact GeometricTrace.residual_cuspidal Y.terms Y.trace f Y.tests Y.roots Y.space
    ho Y.support hf h (he f) hl hsp hc hg hr

end TraceExpansion
end Langlands.Stabilization.Geometric
