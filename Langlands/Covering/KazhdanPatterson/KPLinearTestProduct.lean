import Langlands.Covering.KazhdanPatterson.KPLinearCanonicalAction
import Langlands.Covering.KazhdanPatterson.KPFiniteTestProduct
import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicGL
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation OperatorDeterminantSlice CompletionPadic
open Langlands.Unramified Langlands.Correspondence Langlands.Analysis.OperatorIdeals

attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity RestrictedTensor
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option Elab.async false
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "P" => cuspidalRealizationClosure K r S
variable (v : Global.FinitePlace K) (e : FiniteCompletion K v ≃+* (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
local notation "Fv" => (NumberField.HeightOneSpectrum.adicAbv K v).Completion

/-- The good or bad finite place in the absolute value completion model. -/
def kpLinearTestPlace (r : ℕ) : GeneralLinear (r + 1) Fv →* AdelicGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) :=
  (kpLinearPlaceMap K r v).comp (Matrix.GeneralLinearGroup.map e.symm.toRingHom)

theorem kpLinearTestPlace_continuous (he : Continuous e ∧ Continuous e.symm) (x : P) :
    Continuous fun g => kpLinearClosureAction S hS (kpLinearTestPlace v e r g) x := by
  have h : Continuous fun g => kpLinearClosureAction S hS (kpLinearPlaceMap K r v g) x :=
    ((continuous_canonicalL2RightAction_orbit hGL x.val).comp
      ((continuous_ofPlace K _ (.inr v)).comp
        (localGLHomeomorph K (r + 1) (.inr v)).symm.continuous)).subtype_mk _
  exact h.comp (generalLinearContinuousMulEquiv e he.1 he.2 (r + 1)).symm.continuous

theorem kpLinearTestPlace_separates {W : Type} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear (r+1) Fv) W)
    (ht : IsCuspidalRealizationLocalComponent S v
      (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map e.toRingHom))) :
    OccurrencesSeparate (kpLinearClosureAction S hS) (kpLinearTestPlace v e r) τ := by
  obtain ⟨j, hj, hjv⟩ := kpLinearClosureAction_dense S hS
  intro B B' h
  apply DFunLike.coe_injective
  apply hj.equalizer B.continuous B'.continuous
  funext x
  let L := (B - B').toLinearMap.comp j
  have hker : CompactSplitting.isotypicPart
      (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map e.toRingHom))
      (S.realization.localRepresentation v) ≤ LinearMap.ker L := by
    refine iSup_le fun T => ?_
    rintro _ ⟨y, rfl⟩
    have ht' : IsOccurrence (kpLinearClosureAction S hS) (kpLinearTestPlace v e r) τ
        (j.comp T.toLinearMap) := by
      intro g u
      let a := Matrix.GeneralLinearGroup.map e.symm.toRingHom g
      have ha : Matrix.GeneralLinearGroup.map e.toRingHom a = g := by
        ext i k
        exact e.apply_symm_apply (g i k)
      change j (T.toLinearMap (τ g u)) = kpLinearClosureAction S hS (kpLinearPlaceMap K r v a)
        (j (T.toLinearMap u))
      rw [← hjv v a]
      apply congrArg j
      have he := Representation.IntertwiningMap.isIntertwining
        (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map e.toRingHom))
        (S.realization.localRepresentation v) T a u
      change T.toLinearMap (τ (Matrix.GeneralLinearGroup.map e.toRingHom a) u) = _ at he
      rw [ha] at he
      exact he
    exact sub_eq_zero.mpr (h _ ht' y)
  rw [ht.2] at hker
  exact sub_eq_zero.mp (show B (j x) - B' (j x) = 0 from hker (show x ∈ (⊤ : Submodule ℂ S.Space) from Submodule.mem_top))

attribute [local instance] closureComplete
open Langlands.HarmonicAnalysis

variable (V : Finset (Global.FinitePlace K))
  (E : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (NumberField.HeightOneSpectrum.adicAbv K w).Completion)
  (hE : ∀ w, Continuous (E w) ∧ Continuous (E w).symm)

local notation "G₀" => fun w : V => GeneralLinear (r + 1)
  (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion
local notation "ι₀" => fun w : V => kpLinearTestPlace w.val (E w.val) r
local notation "hc₀" => fun w : V => kpLinearTestPlace_continuous S hS w.val (E w.val) (hE w.val)

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

open scoped Classical
variable [∀ w : V, MeasurableSpace (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion)]
  [∀ w : V, BorelSpace (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion)]
  (m : ∀ w : V, Measure (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion))
  [∀ w, (m w).IsHaarMeasure]

/-- The selected finite tests acting on a cuspidal closure. -/
def kpLinearClosureTestProduct (f : ∀ w, SchwartzBruhat ((G₀) w)) : P →L[ℂ] P :=
  kpFiniteTestProduct (G := G₀) m (kpLinearClosureAction S hS) ι₀ (kpLinearClosureAction_norm S hS) hc₀ f

set_option maxHeartbeats 2400000 in
/-- Nonvanishing of one compressed trace gives the nonzero factor for all tests. -/
theorem exists_kpLinearClosureTestProduct_factor
    {U : V → Type} [∀ w, AddCommGroup (U w)] [∀ w, Module ℂ (U w)]
    (τ : ∀ w, Representation ℂ ((G₀) w) (U w)) (hτ : ∀ w, IsAdmissible (τ w))
    (hirr : ∀ w, (τ w).IsIrreducible)
    (hi : ∀ w : V, IsCuspidalRealizationLocalComponent S w.val
      (MonoidHom.comp (τ w) (Matrix.GeneralLinearGroup.map (E w.val).toRingHom)))
    (L : P →L[ℂ] P) (hL : ∀ w g, L ∘L kpLinearClosureAction S hS ((ι₀) w g) =
      kpLinearClosureAction S hS ((ι₀) w g) ∘L L)
    (ht : ∀ f, IsTraceClass (kpLinearClosureTestProduct S hS V E hE m f ∘L L))
    (hne : ∃ f, operatorTrace (kpLinearClosureTestProduct S hS V E hE m f ∘L L) ≠ 0) :
    ∃ b : ℂ, b ≠ 0 ∧ ∀ f, operatorTrace (kpLinearClosureTestProduct S hS V E hE m f ∘L L) =
      b * ∏ w, Character.distribution (m w) (τ w) (hτ w) (f w) := by
  classical
  have hcomm (p q : V) (hpq : p ≠ q) (g : (G₀) p) (h : (G₀) q) :
      kpLinearClosureAction S hS ((ι₀) p g) ∘L kpLinearClosureAction S hS ((ι₀) q h) =
      kpLinearClosureAction S hS ((ι₀) q h) ∘L kpLinearClosureAction S hS ((ι₀) p g) :=
    ofPlace_act_comm (F := K) (G := GLG) (π := kpLinearClosureAction S hS)
      p.val q.val (fun he => hpq (Subtype.ext he))
      ((localGLEquiv K (r+1) (.inr p.val)).symm (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom g))
      ((localGLEquiv K (r+1) (.inr q.val)).symm (Matrix.GeneralLinearGroup.map (E q.val).symm.toRingHom h))
  obtain ⟨b, hb⟩ := exists_kpFiniteTestProduct_trace (G := G₀) (ρ := τ) m (kpLinearClosureAction S hS) ι₀
    (kpLinearClosureAction_norm S hS) hc₀ hτ hirr
    (fun w => kpLinearTestPlace_separates S hS w.val (E w.val) (τ w) (hi w)) hcomm L hL ht
  refine ⟨b, ?_, hb⟩
  obtain ⟨f, hf⟩ := hne
  intro h
  exact hf ((hb f).trans (by rw [h, zero_mul]))

end Langlands.KazhdanPatterson
