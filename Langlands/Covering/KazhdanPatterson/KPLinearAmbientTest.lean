import Langlands.Covering.KazhdanPatterson.KPLinearAmbientProjection
import Langlands.Covering.KazhdanPatterson.KPLinearCuspidalSum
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
set_option maxHeartbeats 2200000
set_option quotPrecheck false
set_option Elab.async false
variable (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (r : ℕ)
  (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "P" => cuspidalRealizationClosure K r S

local notation "eGL" => GeneralLinearGroupPoints.adelicHomeomorph K (r + 1)

attribute [local instance] closureComplete sphericalComplete
local notation "L₂" => Lp ℂ 2 (canonicalMeasure K GLG)
local notation "R" => canonicalL2BoundedRightAction hGL
open Langlands.HarmonicAnalysis ArchimedeanGL

section
variable (v : Global.FinitePlace K) (e : FiniteCompletion K v ≃+* (NumberField.HeightOneSpectrum.adicAbv K v).Completion)

omit [CompactSpace (AdeleQuotient K)] in
theorem kpAmbientTestPlace_continuous (he : Continuous e ∧ Continuous e.symm) (x : L₂) :
    Continuous fun g => R (kpLinearTestPlace v e r g) x := by
  have h : Continuous fun g => R (kpLinearPlaceMap K r v g) x :=
    ((continuous_canonicalL2RightAction_orbit hGL x).comp
      ((continuous_ofPlace K _ (.inr v)).comp
        (localGLHomeomorph K (r + 1) (.inr v)).symm.continuous))
  exact h.comp (generalLinearContinuousMulEquiv e he.1 he.2 (r + 1)).symm.continuous
end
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

local notation "hcR" => fun w : V => kpAmbientTestPlace_continuous K r w.val (E w.val) (hE w.val)
local notation "hnR" => norm_canonicalL2RightAction hGL
local notation "π₀" => kpLinearClosureAction S hS
local notation "hnπ" => kpLinearClosureAction_norm S hS

/-- Finite test product on the entire ordinary quotient. -/
def kpAmbientTestProduct (f : ∀ w, SchwartzBruhat ((G₀) w)) : L₂ →L[ℂ] L₂ :=
  kpFiniteTestProduct (G := G₀) m R ι₀ hnR hcR f

local notation "T" => kpAmbientTestProduct K r V E hE m
local notation "T₀" => kpLinearClosureTestProduct S hS V E hE m

theorem kpAmbientTestProduct_subtype (f : ∀ w, SchwartzBruhat ((G₀) w)) (x : P) :
    T f x.val = (T₀ f x).val := by
  let B := fun w : V => heckeOperator (m w) R ((ι₀) w) hnR ((hcR) w) (f w)
  let C := fun w : V => heckeOperator (m w) π₀ ((ι₀) w) hnπ ((hc₀) w) (f w)
  have he (w : V) (z : P) : B w z.val = (C w z).val := by
    change B w z.val = (P).subtypeL (C w z)
    have hi : Integrable (fun g => f w g • π₀ ((ι₀) w g) z) (m w) :=
      Langlands.Analysis.isometricActionIntegrand_integrable (m w) ((π₀).comp ((ι₀) w))
        (fun _ x => hnπ _ x) (fun x => ((hc₀) w x).aestronglyMeasurable) (f w) ((f w).integrable (m w)) z
    exact (P).subtypeL.integral_comp_comm hi
  have aux (l : List V) : (l.map B).prod x.val = ((l.map C).prod x).val := by
    induction l with
    | nil => rfl
    | cons w t ih => simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, he]
  exact aux Finset.univ.toList

omit [CompactSpace (AdeleQuotient K)] in
theorem kpAmbientTestProduct_comm_outside (f : ∀ w, SchwartzBruhat ((G₀) w))
    (v : Global.FinitePlace K) (hv : v ∉ V) (g : FiniteLocalGL K (r+1) v) :
    Commute (R (kpLinearPlaceMap K r v g)) (T f) := by
  refine kpFiniteTestProduct_comm (G := G₀) m R ι₀ hnR hcR f _ (fun p y => ?_)
  exact ofPlace_act_comm (F := K) (G := GLG) (π := R) v p.val (fun he => hv (he.symm ▸ p.property))
    ((localGLEquiv K (r+1) (.inr v)).symm g)
    ((localGLEquiv K (r+1) (.inr p.val)).symm (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom y))

variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (ν : Measure (InfiniteAdelicGL K (r+1))) [ν.IsHaarMeasure]

/-- Ordinary finite tests at `V` together with the compressed smooth correlation. -/
def kpAmbientTest (φ : SmoothCompactKernel K (r+1)) (f : ∀ w, SchwartzBruhat ((G₀) w)) : L₂ →L[ℂ] L₂ :=
  T f ∘L kpAmbientArchSquare K r V ν φ

local notation "Test" => kpAmbientTest K r V E hE m ν

omit [CompactSpace (AdeleQuotient K)] in
theorem kpAmbientTest_outside (φ : SmoothCompactKernel K (r+1)) (f : ∀ w, SchwartzBruhat ((G₀) w))
    (v : Global.FinitePlace K) (hv : v ∉ V) (x : L₂) (g) (hg : g ∈ sphericalSubgroup (padicField v) r) :
    canonicalL2LocalAction K r v g (Test φ f x) = Test φ f x := by
  let z := kpAmbientArchSquare K r V ν φ x
  have hz : R (kpLinearPlaceMap K r v g) z = z := kpAmbientSphericalProjection_outside K r V v hv g hg _
  exact (DFunLike.congr_fun (kpAmbientTestProduct_comm_outside K r V E hE m f v hv g).eq z).trans
    (congrArg (T f) hz)

theorem kpAmbientTest_compression (φ : SmoothCompactKernel K (r+1)) (f : ∀ w, SchwartzBruhat ((G₀) w)) :
    kpLinearCompression K r (Test φ f) ⟨S, hS⟩ = T₀ f ∘L kpLinearArchSquare S hS ν V φ := by
  apply ContinuousLinearMap.ext
  intro x
  change (P).orthogonalProjectionOnto (T f (kpAmbientArchSquare K r V ν φ x.val)) = _
  rw [kpAmbientArchSquare_subtype K r S hS V, kpAmbientTestProduct_subtype K r S hS V]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _

theorem kpAmbientTest_compression_traceClass (φ : SmoothCompactKernel K (r+1))
    (f : ∀ w, SchwartzBruhat ((G₀) w)) :
    IsTraceClass (kpLinearCompression K r (Test φ f) ⟨S, hS⟩) := by
  rw [kpAmbientTest_compression K r S hS V E hE m ν]
  exact kpLinearArchSquare_traceClass S hS ν V E hE m φ f

theorem exists_kpAmbientTest_compression_trace_ne_zero (hne : kpLinearSphericalProjection S hS V ≠ 0) :
    ∃ φ : SmoothCompactKernel K (r+1), ∃ f, operatorTrace (kpLinearCompression K r (Test φ f) ⟨S, hS⟩) ≠ 0 := by
  obtain ⟨φ, f, hf⟩ := exists_kpLinearArchSquare_trace_ne_zero S hS ν V E hE m hne
  refine ⟨φ, f, ?_⟩
  rw [kpAmbientTest_compression K r S hS V E hE m ν]
  exact hf

end Langlands.KazhdanPatterson
