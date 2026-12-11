import Langlands.BaseChange.Unitary.SimilitudeFieldCorrespondence
import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma
import Langlands.BaseChange.Unitary.SimilitudeRegularOrbitalMeasures
import Langlands.BaseChange.Unitary.SimilitudeRegularUnitIntegrability
import Batteries.Tactic.OpenPrivate

open private centralizerIdEquiv from Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma

/-! # Assembly of the regular unit identity in the quadratic field case -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
open Langlands.TraceFormula MeasureTheory
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion
open scoped BigOperators

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

private theorem sum_eq_sum_subtype_of_zero' {I : Type*} [Fintype I] (p : I → Prop)
    [DecidablePred p] (f : I → ℂ) (h : ∀ i, ¬ p i → f i = 0) :
    (∑ i, f i) = ∑ i : {i // p i}, f i.val := by
  calc
    _ = ∑ i ∈ Finset.univ.filter p, f i := by
      symm
      exact Finset.sum_filter_of_ne (fun i _ hf => by
        by_contra hp
        exact hf (h i hp))
    _ = _ := by rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

private theorem coe_mpr_apply {G : Type*} [Group G] [TopologicalSpace G] {A B B' : Subgroup G}
    (hB : B = B') (pf : (A ≃ₜ* B) = (A ≃ₜ* B')) (e : A ≃ₜ* B') (z : A) :
    ((pf.mpr e) z : G) = e z := by
  subst hB
  rfl

/-- The identification of the similitude centralizer with the twisted centralizer for the
identity twist is the identity on underlying elements. -/
theorem SimilitudeModel.coe_centralizerIdEquiv {S : Type*} [CommRing S] [TopologicalSpace S]
    {n : ℕ} (C : SimilitudeModel S n) (x : C.G) (z : C.centralizer x) :
    (centralizerIdEquiv C x z : C.G) = z := by
  unfold centralizerIdEquiv
  exact coe_mpr_apply (by rw [twistedCentralizer_id]) _ _ z

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem regularUnitMatching_of_field (D : UnramifiedSimilitudeDatum F n)
    (hC : IsField D.base.M)
    (hReps : ∀ γ : D.base.G, D.base.IsRegularSemisimple γ →
      Nonempty (ConjugacyRepresentatives (MonoidHom.id D.base.G)
        {x | D.base.IsStablyConjugate γ x}) ∧
      Nonempty (ConjugacyRepresentatives D.action.toMonoidHom {δ | D.IsNormOf γ δ})) :
    RegularStableMatching D D.base.sphericalUnit D.upper.sphericalUnit := by
  intro γ hγ
  classical
  dsimp only
  refine ⟨(hReps γ hγ).1, (hReps γ hγ).2, ?_⟩
  intro rG rH μ hμ hF hL
  refine ⟨D.exists_regularOrbitalMeasures hγ μ hF hL, ?_⟩
  rintro oG oH ⟨hoG, hoH⟩
  obtain ⟨hDom, hDVR, -, -, -⟩ := fixedPoints_arithmeticFrobenius_pow F
  let := hDom
  let := hDVR
  obtain ⟨P⟩ := D.nonempty_fieldCompletedCoordinates hC
  have : D.base.normalizedHaar.IsHaarMeasure := by
    unfold SimilitudeModel.normalizedHaar; infer_instance
  have : D.upper.normalizedHaar.IsHaarMeasure := by
    unfold SimilitudeModel.normalizedHaar; infer_instance
  let θG := MonoidHom.id D.base.G
  let θH := D.action.toMonoidHom
  let fG := (D.base.K.subgroup : Set D.base.G).indicator (fun _ => (1 : ℂ))
  let fH := (D.upper.K.subgroup : Set D.upper.G).indicator (fun _ => (1 : ℂ))
  have hfG : (D.base.sphericalUnit : D.base.G → ℂ) = fG := rfl
  have hfH : (D.upper.sphericalUnit : D.upper.G → ℂ) = fH := rfl
  let : TopologicalSpace (FractionRing (Integers F)) := frobeniusCompletionTopology F
  let : ValuativeRel (FractionRing (Integers F)) := frobeniusCompletionValuativeRel F
  let : IsValuativeTopology (FractionRing (Integers F)) :=
    frobeniusCompletion_isValuativeTopology F
  let SG (i : Fin rG.count) := Nonempty (twistedFixedCosets θG (rG.rep i).val D.base.K.subgroup)
  let SH (j : Fin rH.count) := Nonempty (twistedFixedCosets θH (rH.rep j).val D.upper.K.subgroup)
  let I := {i // SG i}
  let J := {j // SH j}
  let IG (i : Fin rG.count) := Integrable (twistedOrbitFunction θG (rG.rep i).val fG)
    (oG.quotient (rG.rep i))
  let IH (j : Fin rH.count) := Integrable (twistedOrbitFunction θH (rH.rep j).val fH)
    (oH.quotient (rH.rep j))
  let OG (i : Fin rG.count) := twistedOrbitalIntegral θG (rG.rep i).val (oG.quotient (rG.rep i)) fG
  let OH (j : Fin rH.count) := twistedOrbitalIntegral θH (rH.rep j).val (oH.quotient (rH.rep j)) fH
  obtain ⟨e, he⟩ := P.supportedRegularRepresentativesEquiv γ rG rH
  have hGint (i : Fin rG.count) : IG i := by
    obtain ⟨-, h, hh⟩ := (show D.base.IsStablyConjugate γ (rG.rep i).val from (rG.rep i).property)
    have hreg : D.base.IsRegularSemisimple (rG.rep i).val := by
      have hc := D.base.unitary.isRegularSemisimple_conj hγ h
      rwa [hh] at hc
    exact D.base.integrable_regularUnit (rG.rep i) hreg D.base.normalizedHaar
      D.base.normalizedHaar_K oG
  have hMatch (i : I) : (IG i.val ↔ IH (e.toFun i).val) ∧ OG i.val = OH (e.toFun i).val := by
    obtain ⟨c, hc⟩ := he i
    exact P.compare_regularUnitOrbitalIntegrals hγ (rG.rep i.val) (rH.rep (e.toFun i).val) hc
      D.base.normalizedHaar D.upper.normalizedHaar D.base.normalizedHaar_K
      D.upper.normalizedHaar_K oG oH μ (hF (rG.rep i.val)).property (rG.rep i.val).property.1
      (hL (rH.rep (e.toFun i).val)).property (rH.rep (e.toFun i).val).property.1
      (centralizerIdEquiv D.base (rG.rep i.val).val)
      (D.base.coe_centralizerIdEquiv (rG.rep i.val).val) (hoG (rG.rep i.val))
      (hoH (rH.rep (e.toFun i).val))
  have hGzero (i : Fin rG.count) (hi : ¬ SG i) : OG i = 0 :=
    (unitVanishing_of_no_fixedCosets θG (rG.rep i).val D.base.K.openSubgroup hi).2
      (oG.quotient (rG.rep i))
  have hHzero (j : Fin rH.count) (hj : ¬ SH j) :=
    unitVanishing_of_no_fixedCosets θH (rH.rep j).val D.upper.K.openSubgroup hj
  refine ⟨hGint, ?_, ?_⟩
  · intro j
    by_cases hj : SH j
    · obtain ⟨i, hi⟩ := e.surjective (⟨j, hj⟩ : J)
      change IH j
      have hij : (e.toFun i).val = j := congrArg Subtype.val hi
      rw [← hij]
      exact (hMatch i).1.mp (hGint i.val)
    · change IH j
      unfold IH
      have hz : twistedOrbitFunction θH (rH.rep j).val fH = 0 := (hHzero j hj).1
      rw [hz]
      exact integrable_zero _ ℂ _
  · unfold ConjugacyRepresentatives.signedOrbitalIntegral
    simp only [one_mul]
    change (∑ i, OG i) = ∑ j, OH j
    calc
      _ = ∑ i : I, OG i.val := sum_eq_sum_subtype_of_zero' SG OG hGzero
      _ = ∑ i : I, OH (e.toFun i).val := Finset.sum_congr rfl fun i _ => (hMatch i).2
      _ = ∑ j : J, OH j.val := Equiv.sum_comp e (fun j : J => OH j.val)
      _ = _ := (sum_eq_sum_subtype_of_zero' SH OH
        (fun j hj => (hHzero j hj).2 (oH.quotient (rH.rep j)))).symm

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
