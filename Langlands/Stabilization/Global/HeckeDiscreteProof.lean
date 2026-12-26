import Langlands.Stabilization.Global.HeckeDiscrete
import Langlands.Stabilization.Spectral.VisiblePartition

/-! # Agreement of the global discrete trace and all ordinary level expansions -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral

universe r
namespace HeckeDiscrete
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)
  {Q : Type r} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)

local notation "μ" => (Measure.haar : Measure (AdelicGroupPoints F X.G))
local notation "ρ" => canonicalL2RightAction F X.G centralSplitTorusCharacter D.reductive
local notation "hρ" => norm_canonicalL2RightAction D.reductive
local notation "B" => canonicalIntegratedAction F X.G D.reductive

private theorem operator_add (f g : X.D.space) :
    D.operator q t c (f + g) = D.operator q t c f + D.operator q t c g := by
  have he : B (f + g).val (D.test _) = B f.val (D.test f) + B g.val (D.test g) := by
    apply ContinuousLinearMap.ext
    intro x
    have hi (a : X.D.space) : Integrable (fun z => a.val z • ρ z x) μ :=
      isometricActionIntegrand_integrable μ (boundedAction ρ hρ) hρ
        (CanonicalSelectedTrace.orbit D.reductive) a.val (D.test a) x
    change (∫ z, (f.val z + g.val z) • ρ z x ∂μ) =
      (∫ z, f.val z • ρ z x ∂μ) + ∫ z, g.val z • ρ z x ∂μ
    simp only [add_smul, integral_add (hi f) (hi g)]
  simp only [operator, summandCompression, he, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add]

private theorem operator_smul (a : ℂ) (f : X.D.space) :
    D.operator q t c (a • f) = a • D.operator q t c f := by
  have he : B (a • f).val (D.test _) = a • B f.val (D.test f) := by
    apply ContinuousLinearMap.ext
    intro x
    change (∫ z, (a * f.val z) • ρ z x ∂μ) = a • ∫ z, f.val z • ρ z x ∂μ
    simp only [mul_smul, integral_smul]
  simp only [operator, summandCompression, he, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul]

theorem existsUnique_isTrace (ht : ∀ f, IsTraceClass (D.operator q t c f)) :
    ∃! R, D.IsTrace q t c R := by
  let R : X.D.space →ₗ[ℂ] ℂ := {
    toFun f := operatorTrace (D.operator q t c f)
    map_add' f g := by rw [D.operator_add q t c f g, operatorTrace_add _ _ (ht f) (ht g)]
    map_smul' a f := by rw [D.operator_smul q t c a f, operatorTrace_smul _ _ (ht f)]; rfl }
  exact ⟨R, fun f => ⟨ht f, rfl⟩, fun _ h => LinearMap.ext fun f => (h f).2⟩

variable {S : Finset (FinitePlace F)}
local notation "K" => CanonicalSelectedTrace.outside (G := X.G) X.U.K S

theorem visiblePartition (hc : D.Covers q t c) (h : X.V ⊆ S) :
    VisiblePartition K (D.parts q t c) (fun a : (D.level S h).fibre (q ∘ classOf) t c =>
      (D.level S h).ordinaryParts D.reductive a.val) where
  subset a _ ha := ⟨S, h, a, ha⟩
  disjoint := (hc S h).1
  covers := (hc S h).2

/-- For the identity twist the defining sum includes every isotypic part. -/
private theorem ordinary_term (A : Set (isotypicParts ρ hρ)) (f : X.Level S)
    (hf : Integrable f.val μ) (hr : ∀ k ∈ K, ∀ x, ρ k (B f.val hf x) = B f.val hf x)
    (ht : IsTraceClass (summandCompression (space A) (B f.val hf))) :
    CanonicalSelectedTrace.term D.reductive (LinearIsometryEquiv.refl ℂ _) A K f.val hf =
      operatorTrace (summandCompression (space A) (B f.val hf)) := by
  have he (E : A) : twistImage (LinearIsometryEquiv.refl ℂ _) E.val.val = E.val.val := by
    ext x
    rw [mem_twistImage]
    change (∃ y ∈ E.val.val, y = x) ↔ x ∈ E.val.val
    simp
  exact ((Equiv.subtypeUnivEquiv he).hasSum_iff.mpr (VisiblePartition.hasSum_fixed A hr ht)).tsum_eq

theorem atLevels_of_isTrace (hc : D.Covers q t c) {R : X.D.space →ₗ[ℂ] ℂ}
    (hR : D.IsTrace q t c R) : D.AtLevels q t c R := by
  intro S h f
  let J := D.level S h
  let T := J.fibre (q ∘ classOf) t c
  let hf := D.test (includeLevel f)
  have hr : ∀ k ∈ CanonicalSelectedTrace.outside (G := X.G) X.U.K S,
      ∀ x, ρ k (B f.val hf x) = B f.val hf x := by
    intro k hk x
    exact action_leftFixed ρ hρ μ (CanonicalSelectedTrace.orbit D.reductive) f.val hf k
      (fun y => (f.property.2 k hk y).1) x
  obtain ⟨ht, he⟩ := hR (includeLevel f)
  have P := D.visiblePartition q t c hc h
  have hc' (a : T) := P.traceClass ht a
  have ha (a : T) : J.ordinaryTerm D.reductive f hf a.val =
      operatorTrace (J.ordinaryOp D.reductive f hf a.val) :=
    D.ordinary_term _ f hf hr (hc' a)
  have hs : HasSum (fun a : T => operatorTrace (J.ordinaryOp D.reductive f hf a.val))
      (R (includeLevel f)) := he.symm ▸ P.hasSum hr ht
  exact ⟨fun a => ⟨hc' a, ha a⟩, hs, hs.congr_fun ha⟩

theorem atLevels_unique (hl : HeckeLevelsStatement) {R R' : X.D.space →ₗ[ℂ] ℂ}
    (hR : D.AtLevels q t c R) (hR' : D.AtLevels q t c R') : R = R' := by
  apply LinearMap.ext
  intro f
  obtain ⟨b, hb⟩ := f.property.2.2.2
  obtain ⟨S, h, hs⟩ := (hl X.D X.U.K X.levels).2.1 b X.V
  let g : X.Level S := ⟨f.val, (hs S le_rfl).2 f.val f.property hb⟩
  exact (hR S h g).2.1.unique (hR' S h g).2.1

end HeckeDiscrete

theorem heckeDiscrete : HeckeDiscreteStatement.{r} := by
  intro hl F _ _ X _ _ D Q q t c hc ht
  have hex := D.existsUnique_isTrace q t c ht
  refine ⟨hex, fun R => ⟨D.atLevels_of_isTrace q t c hc, fun h => ?_⟩⟩
  obtain ⟨R', hR', -⟩ := hex
  rw [D.atLevels_unique q t c hl h (D.atLevels_of_isTrace q t c hc hR')]
  exact hR'

end Langlands.Stabilization.Global
