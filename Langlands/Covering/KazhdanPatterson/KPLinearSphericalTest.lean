import Langlands.Covering.KazhdanPatterson.KPLinearLevelSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.HarmonicAnalysis Langlands.TraceFormula.RestrictedTensor
open Langlands.Analysis.OperatorIdeals
section Finite
variable {A : Type} [Group A] {S : Type} [Fintype S] [DecidableEq S]
  {G : S → Type} [∀ p, Group (G p)] [∀ p, TopologicalSpace (G p)]
  [∀ p, IsTopologicalGroup (G p)] [∀ p, MeasurableSpace (G p)] [∀ p, BorelSpace (G p)]
  [∀ p, SecondCountableTopology (G p)] (μ : ∀ p, Measure (G p)) [∀ p, (μ p).IsHaarMeasure]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : A →* (E →L[ℂ] E)) (j : ∀ p, G p →* A) (hn : ∀ a x, ‖π a x‖ = ‖x‖)
  (hc : ∀ p x, Continuous fun g => π (j p g) x)
variable [∀ p, T2Space (G p)] [∀ p, LocallyCompactSpace (G p)]
  [∀ p, TotallyDisconnectedSpace (G p)]
  (f : ∀ p, SchwartzBruhat (G p))

local notation "H" => fun p => heckeOperator (μ p) π (j p) hn (hc p) (f p)

omit [Fintype S] [DecidableEq S] in
private theorem hecke_level (p : S) : ∃ U : OpenSubgroup (G p), ∀ g ∈ U, π (j p g) * (H) p = (H) p := by
  obtain ⟨U, _, _, h⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance (G p) {f p} ⊤
  refine ⟨U, fun g hg => ContinuousLinearMap.ext fun x => ?_⟩
  have hf (a : G p) : f p (g * a) = f p a := (h (f p) (by simp)).1 ⟨g, hg⟩ a
  have hi : Integrable (fun a => f p a • π (j p a) x) (μ p) :=
    Langlands.Analysis.isometricActionIntegrand_integrable (μ p) (π.comp (j p)) (fun a y => hn _ y)
      (fun y => (hc p y).aestronglyMeasurable) (f p) ((f p).integrable (μ p)) x
  change π (j p g) ((H) p x) = (H) p x
  rw [heckeOperator_apply, ← (π (j p g)).integral_comp_comm hi]
  refine Eq.trans ?_ (integral_mul_left_eq_self (μ := μ p) (fun a => f p a • π (j p a) x) g)
  exact integral_congr_ae (Filter.Eventually.of_forall fun a => by
    simp only [hf, map_smul, map_mul, mul_apply_eq_comp])

omit [∀ p, IsTopologicalGroup (G p)] [Fintype S] [DecidableEq S] [∀ p, T2Space (G p)] [∀ p, LocallyCompactSpace (G p)]
    [∀ p, TotallyDisconnectedSpace (G p)] in
private theorem hecke_comm (p : S) (B : E →L[ℂ] E) (hB : ∀ g, B ∘L π (j p g) = π (j p g) ∘L B) :
    Commute B ((H) p) :=
  integratedIsometricAction_comm (μ p) (π.comp (j p)) (fun _ x => hn _ x)
    (fun x => (hc p x).aestronglyMeasurable) (f p) ((f p).integrable (μ p)) B hB

theorem exists_kpFiniteTestProduct_level
    (hcomm : ∀ p q, p ≠ q → ∀ g h, π (j p g) ∘L π (j q h) = π (j q h) ∘L π (j p g)) :
    ∃ U : ∀ p, OpenSubgroup (G p), ∀ p, ∀ g ∈ U p,
      π (j p g) * kpFiniteTestProduct μ π j hn hc f = kpFiniteTestProduct μ π j hn hc f := by
  choose U hU using hecke_level μ π j hn hc f
  refine ⟨U, fun p g hg => ?_⟩
  have aux (l : List S) (hp : p ∈ l) : π (j p g) * (l.map H).prod = (l.map H).prod := by
    induction l with
    | nil => simp at hp
    | cons q l ih =>
      rw [List.map_cons, List.prod_cons, ← mul_assoc]
      by_cases hpq : p = q
      · subst q; rw [hU p g hg]
      · rw [(hecke_comm μ π j hn hc f q _ (hcomm p q hpq g)).eq, mul_assoc,
          ih ((List.mem_cons.mp hp).resolve_left hpq)]
  exact aux Finset.univ.toList (by simp)

omit [DecidableEq S] [∀ p, IsTopologicalGroup (G p)] [∀ p, T2Space (G p)] [∀ p, LocallyCompactSpace (G p)] [∀ p, TotallyDisconnectedSpace (G p)] in
theorem kpFiniteTestProduct_comm (B : E →L[ℂ] E)
    (hB : ∀ p g, B ∘L π (j p g) = π (j p g) ∘L B) :
    Commute B (kpFiniteTestProduct μ π j hn hc f) := by
  refine Commute.list_prod_right _ _ fun a ha => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
  exact hecke_comm μ π j hn hc f p B (hB p)

end Finite

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.MeasureTheory
open scoped _root_.CategoryTheory.MonObj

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
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option Elab.async false
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "P" => cuspidalRealizationClosure K r S

attribute [local instance] closureComplete sphericalComplete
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

/-- The selected finite tests with joint spherical projection at the remaining places. -/
def kpLinearSphericalTest (f : ∀ w, SchwartzBruhat ((G₀) w)) : P →L[ℂ] P :=
  kpLinearClosureTestProduct S hS V E hE m f ∘L kpLinearSphericalProjection S hS V

local notation "Q" => kpLinearSphericalProjection S hS V

theorem kpLinearSphericalTest_traceClass (f : ∀ w, SchwartzBruhat ((G₀) w)) :
    IsTraceClass (kpLinearSphericalTest S hS V E hE m f) := by
  have hcomm (p q : V) (hpq : p ≠ q) (g : (G₀) p) (h : (G₀) q) :
      kpLinearClosureAction S hS ((ι₀) p g) ∘L kpLinearClosureAction S hS ((ι₀) q h) =
      kpLinearClosureAction S hS ((ι₀) q h) ∘L kpLinearClosureAction S hS ((ι₀) p g) :=
    ofPlace_act_comm (F := K) (G := GLG) (π := kpLinearClosureAction S hS)
      p.val q.val (fun he => hpq (Subtype.ext he))
      ((localGLEquiv K (r+1) (.inr p.val)).symm (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom g))
      ((localGLEquiv K (r+1) (.inr q.val)).symm (Matrix.GeneralLinearGroup.map (E q.val).symm.toRingHom h))
  obtain ⟨U, hU⟩ := exists_kpFiniteTestProduct_level (G := G₀) m (kpLinearClosureAction S hS)
    ι₀ (kpLinearClosureAction_norm S hS) hc₀ f hcomm
  let e (v : V) := generalLinearContinuousMulEquiv (E v.val) (hE v.val).1 (hE v.val).2 (r+1)
  let W (v : V) : OpenSubgroup (FiniteLocalGL K (r+1) v.val) :=
    (U v).comap (e v).toMonoidHom (e v).continuous
  let T := kpLinearClosureTestProduct S hS V E hE m f
  have hQT : Commute Q T := kpFiniteTestProduct_comm (G := G₀) m (kpLinearClosureAction S hS)
    ι₀ (kpLinearClosureAction_norm S hS) hc₀ f Q (fun p g =>
      kpLinearSphericalProjection_comm S hS V p.val p.property
        (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom g))
  refine kpLinearLevelSpace_traceClass S hS V W _ fun x => ⟨?_, ?_⟩
  · change (T * Q) x ∈ kpLinearSphericalSpace S hS V
    rw [← hQT.eq]
    exact (kpLinearSphericalSpace S hS V).starProjection_apply_mem (T x)
  · intro p g hg
    have h := hU p (e p g) hg
    have he : (ι₀) p (e p g) = kpLinearPlaceMap K r p.val g :=
      congrArg (kpLinearPlaceMap K r p.val) ((e p).symm_apply_apply g)
    exact (congrArg (fun a => kpLinearClosureAction S hS a (T (Q x))) he.symm).trans
      (congrArg (fun B : P →L[ℂ] P => B (Q x)) h)

theorem exists_kpLinearSphericalTest_trace_ne_zero (hne : Q ≠ 0) :
    ∃ f, operatorTrace (kpLinearSphericalTest S hS V E hE m f) ≠ 0 :=
  exists_kpLinearSphericalProjection_trace_ne_zero S hS V E hE m hne
    (kpLinearSphericalTest_traceClass S hS V E hE m)

theorem exists_kpLinearSphericalTest_factor (hne : Q ≠ 0)
    {U : V → Type} [∀ w, AddCommGroup (U w)] [∀ w, Module ℂ (U w)]
    (τ : ∀ w, Representation ℂ ((G₀) w) (U w)) (hτ : ∀ w, IsAdmissible (τ w))
    (hirr : ∀ w, (τ w).IsIrreducible)
    (hi : ∀ w : V, IsCuspidalRealizationLocalComponent S w.val
      (MonoidHom.comp (τ w) (Matrix.GeneralLinearGroup.map (E w.val).toRingHom))) :
    ∃ b : ℂ, b ≠ 0 ∧ ∀ f, operatorTrace (kpLinearSphericalTest S hS V E hE m f) =
      b * ∏ w, Character.distribution (m w) (τ w) (hτ w) (f w) :=
  exists_kpLinearClosureTestProduct_factor S hS V E hE m τ hτ hirr hi Q
    (fun p g => kpLinearSphericalProjection_comm S hS V p.val p.property
      (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom g))
    (kpLinearSphericalTest_traceClass S hS V E hE m)
    (exists_kpLinearSphericalTest_trace_ne_zero S hS V E hE m hne)

end Langlands.KazhdanPatterson
