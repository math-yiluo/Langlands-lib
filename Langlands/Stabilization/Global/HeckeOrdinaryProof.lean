import Langlands.Stabilization.Global.HeckeOrdinary
import Langlands.TraceFormula.TwistedDiscrete.DiscreteTwistedTraceProof

/-! # The ordinary main term at a trivial height space -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical RealInnerProductSpace FourierTransform
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Global
universe u

/-- Traces of compressions agree for equal subspaces and equal operators. -/
private theorem trace_compression_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P Q : Submodule ℂ H} [CompleteSpace P] [CompleteSpace Q]
    {B C : H →L[ℂ] H} (hp : P = Q) (hb : B = C) :
    operatorTrace (summandCompression P B) = operatorTrace (summandCompression Q C) := by
  subst Q C
  rfl

namespace HeckeJoint
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] {S : Finset (FinitePlace F)}
  (J : HeckeJoint X S) {hG : IsConnectedReductive X.G}
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  (B : Datum hG A)

local notation "H" => Lp ℂ 2 (canonicalMeasure F X.G)
local notation "ρ" => canonicalL2RightAction F X.G centralSplitTorusCharacter hG
local notation "μ" => (Measure.haar : Measure (AdelicGroupPoints F X.G))

/-- The selected span for a representation equal to the canonical right action
is the space of `ordinaryParts`. -/
private theorem ordinary_span (a : J.pairs) (π : Representation ℂ (AdelicGroupPoints F X.G) H)
    (hπ : ∀ g x, ‖π g x‖ = ‖x‖) (he : π = ρ) :
    ProperLevi.selectedSpan ((J.label a).parts X.U.K S π hπ) = space (J.ordinaryParts hG a) := by
  subst π
  rfl

/-- Equality before integrating in the height parameter. -/
theorem main_trace_ordinary [Subsingleton A] (hξ : B.ξ = 1) (hθ : B.θa = 1)
    (hU : B.U = LinearIsometryEquiv.refl ℂ _) (f : X.Level S) (hf : Integrable f.val μ)
    (a : J.pairs) (p : A) :
    operatorTrace (mainOp (J.label a) X.U.K S B hf p) = operatorTrace (J.ordinaryOp hG f hf a) := by
  have ha : B.action = ρ := by
    ext g x
    rw [Datum.action, characterTwist_apply, hξ]
    simp
  have ht : B.test f.val p = f.val := by
    funext g
    rw [Datum.test_apply, hθ, centralDeterminant_one, Subsingleton.elim p 0]
    simp
  have hi : B.integrated hf p = canonicalIntegratedAction F X.G hG f.val hf := by
    apply ContinuousLinearMap.ext
    intro x
    change (∫ g, B.test f.val p g • B.action g x ∂μ) = ∫ g, f.val g • ρ g x ∂μ
    rw [ht, ha]
  unfold mainOp ordinaryOp
  apply trace_compression_congr (J.ordinary_span a B.action B.norm_action ha)
  rw [hi, hU]
  rfl

end HeckeJoint

theorem heckeOrdinary : HeckeOrdinaryStatement.{u} := by
  intro F _ _ X _ _ S J hG A _ _ _ _ _ _ B hv _ _ _ _ _ _ hξ hθ hU f hf
  let main := fun a : J.pairs => ∫ p, operatorTrace (mainOp (J.label a) X.U.K S B hf p)
  let tr := fun a : J.pairs => operatorTrace (J.ordinaryOp hG f hf a)
  let estimate := fun a : J.pairs =>
    HasTranslateEstimate (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} hG)
      (Measure.haar : Measure (AdelicGroupPoints F X.G)) (space (J.ordinaryParts hG a)) f.val
  have he (a : J.pairs) : main a = tr a := by
    unfold main tr
    simp only [J.main_trace_ordinary B hξ hθ hU f hf, integral_const]
    simp [Measure.real, hv]
  let K := CanonicalSelectedTrace.outside (G := X.G) X.U.K S
  have hK : ∀ k ∈ K, ∀ y, f.val (k * y) = f.val y := fun k hk y => (f.property.2 k hk y).1
  have ht (a : J.pairs) (ha : estimate a) : J.ordinaryTerm hG f hf a = tr a :=
    (CanonicalSelectedTrace.term_eq hG (LinearIsometryEquiv.refl ℂ _) (J.ordinaryParts hG a)
      K discreteTwistedTrace (CanonicalSelectedTrace.ordinaryCovariant hG) f.val hf hK ha).2
  refine ⟨he, ?_, ?_⟩
  · intro a ha
    obtain ⟨hc, hs⟩ := CanonicalSelectedTrace.ordinary hG (J.ordinaryParts hG a) K
      discreteTwistedTrace f.val hf hK ha
    exact ⟨hc, ht a ha, hs⟩
  · intro T hs
    have hm : Summable (fun a : T => main a.val) := hs.of_norm
    have htr : HasSum (fun a : T => tr a.val) (∑' a : T, main a.val) :=
      hm.hasSum.congr_fun fun a => (he a.val).symm
    exact ⟨htr, fun h => htr.congr_fun fun a => ht a.val (h _ a.property)⟩

end Langlands.Stabilization.Global
