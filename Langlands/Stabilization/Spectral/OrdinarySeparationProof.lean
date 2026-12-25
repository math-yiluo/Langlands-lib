import Langlands.Stabilization.Spectral.OrdinarySeparation

/-! # Separation for every label of the ordinary radius sum -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u w z

set_option maxHeartbeats 1600000 in
/-- The ambient family can be assembled at any label before selecting at `j`. -/
theorem ProperFamily.coefficient_independent (h₀ : StandardAtZeroStatement)
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ) (h : ProperInputs.{w})
    [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))]
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (V : Finset (Langlands.Global.FinitePlace F))
    (s j : Label F G D.hsmooth) {f : AdelicGroupPoints F G → ℂ}
    (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G))) :
    coefficient j L V B (R.terms h s L V) hf 0 = coefficient j L V B (R.terms h j L V) hf 0 := by
  let P := R.terms h s L V
  let Q := R.terms h j L V
  have ht : P.intertwiningOp = Q.intertwiningOp := by
    funext i
    obtain ⟨_, _, unique, _⟩ := (h₀ (R.Q i) (R.P i.1) (R.transport i).compatible).2
    have he := (unique _ (R.terms_standard h s L V i)).trans
      (unique _ (R.terms_standard h j L V i)).symm
    apply LinearIsometryEquiv.ext
    intro x
    exact DFunLike.congr_fun he x
  have replaceOp (I : ∀ i : R.Pair, (R.Q i).Space ≃ₗᵢ[ℂ] (R.P i.1).Space)
      (hi : ∀ i, IsIntertwiner (Q.ρQ i) (Q.ρP i.1) (I i)) (he : I = Q.intertwiningOp) :
      {Q with intertwiningOp := I, intertwines := hi} = Q := by
    subst I
    rfl
  have hsel : selected j L V B P = Q := replaceOp P.intertwiningOp P.intertwines ht
  change coefficient j L V B P hf 0 = coefficient j L V B Q hf 0
  rw [coefficient_zero, coefficient_zero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [trace_piDisc, hsel]
  rfl

set_option maxHeartbeats 2200000 in
/-- Use the norm-one slice at every label, with one common ambient family. -/
theorem ordinarySeparation : OrdinarySeparationStatement.{u,w,z} := by
  intro H hsep hrad hell hfibre hw F _ _ G _ _ _ A _ _ _ _ _ D e C κ R h _ _ L hL V K hK
    pairs J f htest label labels s hrows B S P radius
  have rows (j : labels) : HasEllipticSelection R h labels j L V := hrows
  have applyAt (j : labels) := hell H hsep hrad R h S L hL V K hK pairs f htest j (rows j)
  obtain ⟨_, _, _, hf, hs, _, hsum, _⟩ := applyAt s
  have hfun (t : J) : (fun g => B.splitTest (f t) (g, 0)) = f t :=
    funext (ordinaryDatum.splitTest_zero D.hG e (f t))
  have hk (t : J) : Integrable (f t) S.measure := (hfun t) ▸ hs t
  refine ⟨hf, hk, fun t => hsum t radius, ?_⟩
  intro j
  obtain ⟨he, hT, hW, hf', hs', _, _, ha⟩ := applyAt j
  let Q := R.terms h j.val L V
  let W := fun i : R.Pair => (Q.intertwiningOp i : (R.Q i).Space →L[ℂ] (R.P i.1).Space)
  have hb := ha Q.transferOp W hT hW
  have hlabel := he (show B.ξ = 1 from rfl)
  rw [hlabel] at hb
  have hproper (t : J) := hfibre H R h S L hL V labels j (rows j) (htest t) (hf t) (hs t)
  have hu (t : J) : SelectedFourier.shift B.ξ 1 (fun g => B.splitTest (f t) (g, 0)) = f t := by
    rw [show B.ξ = 1 from rfl, SelectedFourier.shift_one, hfun]
  have congr_test {α : Type} (t : J)
      (φ : ∀ {g : AdelicGroupPoints F G → ℂ}, Integrable g S.measure → α)
      {k : AdelicGroupPoints F G → ℂ} (h : Integrable k S.measure) (e : k = f t) :
      φ h = φ (hk t) := by
    subst k
    rfl
  constructor
  · intro t i
    have hc := (hproper t).1 i
    have hx := congr_test t (fun hq => R.fibreOp h S j.val L V hq i) (hs t) (hfun t)
    rw [← hx]
    exact hc.1
  · intro t
    have hdt := hb t
    have hr := ((hproper t).2 Q.transferOp W hT hW).2.2 hw
    have hr' := hr.trans (congr_test t (fun hq => R.orbitSum h S j.val L V hq) (hs t) (hfun t))
    have hx := congr_test t (fun {g} hq => integratedOperator S.measure
      (norm_canonicalL2RightAction D.hG)
      (fun x => (continuous_canonicalL2RightAction_orbit D.hG x).aestronglyMeasurable) g hq)
      (SelectedFourier.integrable_shift 1
        (continuous_subtype_val.comp B.continuous_ξ).aestronglyMeasurable (hs t)) (hu t)
    dsimp only
    rw [← hx, ← hr']
    exact ⟨hdt.1, (R.coefficient_independent H.standard h L V s.val j.val (hf t)).trans hdt.2⟩

end Langlands.Stabilization.Spectral
