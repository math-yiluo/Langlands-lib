import Langlands.Covering.KazhdanPatterson.KPFixedCentreDegreeOneQuotient
import Langlands.Covering.KazhdanPatterson.KPFixedCentreDegreeOneGlobal
import Langlands.Covering.KazhdanPatterson.KPFixedCentreLinearIsolation
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof
import Langlands.Analysis.HilbertSumTransport
import Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessReduction

/-! # Fixed-centre global correspondence for covers of degree one -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity Langlands.ClassFieldTheory.Global.Artin
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation GeneralLinearGroupPoints
open scoped _root_.CategoryTheory.MonObj NNReal Classical
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
namespace KPTraceCoverData
attribute [local instance] trivialCoefficientAction
set_option synthInstance.maxHeartbeats 150000
variable {hζ : (primitiveRoots 1 K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
local notation "B" => (D).cocycle.Extension
local notation "R" => canonicalL2RightAction K GLG centralSplitTorusCharacter hGL
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace ((D).localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup ((D).localCocycle i).Extension := C.group i
private local instance : TopologicalSpace B := (D).adelicTopology
private local instance : IsTopologicalGroup B := (D).adelic_isTopologicalGroup C.levels
open Filter Langlands.Analysis
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
local notation "V" => Global.FinitePlace K
local notation "T" => fun v : V => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "ι" => fun v : V => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs

/-- The covered insertion of any lift of a matrix in the chosen local
coordinates projects to the usual insertion of the original matrix. -/
theorem degreeOneAdelicEquiv_twisted (v : V)
    (b : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion) (hb : Continuous b)
    (hbK : ∀ x : K, b (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (g : FiniteLocalGL K (r+1) v) (x : ((T) v).Extension)
    (hx : projection ((T) v) x = Matrix.GeneralLinearGroup.map b.toRingHom g) :
    C.degreeOneAdelicEquiv ((ι) v x) = kpLinearPlaceMap K r v g := by
  have he : b = (adicComparison v).symm := by
    apply DFunLike.ext'
    refine (HeightOneSpectrum.denseRange_algebraMap K v).equalizer hb (continuous_adicComparison_symm v) ?_
    funext t
    exact (hbK t).trans ((adicComparison v).symm_apply_eq.mpr (adicComparison_algebraMap v t).symm).symm
  subst b
  dsimp only
  rw [degreeOneAdelicEquiv_apply, ContinuousMulEquiv.symm_apply_eq,
    kpNumberFieldAdelicProjection_apply, kpFinitePlaceTwistedAdelicEmbedding,
    MonoidHom.comp_apply,kpFinitePlaceAdelicEmbedding_right]
  have hp : ((kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ).toMonoidHom x).right =
      kpTraceLinearCoordinate v g := hx
  rw [hp]
  exact kpTraceLinearCoordinate.single 1 v g

variable [CompactSpace (AdeleQuotient K)]
  {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
  (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K r)
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ}
  (hχ : S.HasCentralCharacter χ)
  (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
  (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
  (heK : ∀ v (t : K), e v (algebraMap K (FiniteCompletion K v) t) =
    algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion t)
  (hmet : ∀ v, IsKPIrreducibleMeticLocalComponent 1 S v (e v))
local notation "A" => Submodule ℂ (Lp ℂ 2 δ)

include hχ hΩ he heK hmet in
/-- An arbitrary weak lift with the prescribed central action becomes
the ordinary cuspidal closure under any unitary intertwiner over projection. -/
theorem degreeOne_map_weakLift (hs : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (U : Lp ℂ 2 δ ≃ₗᵢ[ℂ] H)
    (hu : ∀ (g : B) (x : Lp ℂ 2 δ), U (kpL2RightAction δ hδ g x) = R (C.degreeOneAdelicEquiv g) (U x))
    {X : A} (hx : C.IsWeakFixedCentreLift e S hδ Ω X) :
    X.map (U.toLinearEquiv : Lp ℂ 2 δ →ₗ[ℂ] H) = cuspidalRealizationClosure K r S := by
  let J := (U.toLinearEquiv : Lp ℂ 2 δ →ₗ[ℂ] H)
  have hi : IsIrreducibleSubrepresentation R (X.map J) := by
    apply (DivisionHeckeClass.isIrreducibleSubrepresentation_comp_iff R
      C.degreeOneAdelicEquiv.toMonoidHom C.degreeOneAdelicEquiv.surjective).mp
    exact hx.1.2.map_linearIsometryEquiv U hu
  apply eq_cuspidalClosure_of_kpLinearOccurrence ⟨S,hs⟩ e he hi
  filter_upwards [hx.2.2] with v hv
  obtain ⟨W,_,_,π,hπ,hm,hir⟩ := hmet v
  obtain ⟨D₀⟩ := C.exists_twistedSplitting v
  have ht := C.degreeOneTarget e (fun u => (he u).2) heK S hχ hΩ v D₀ π hπ hir hm.isAdmissible
  have ht' := (C.globalLift_iff_target_isotypic v e S D₀ Ω _ π ht hx.2.1).mp hv
  obtain ⟨f,⟨hf,hfg⟩,hf0⟩ := ht'.1
  refine ⟨W,_,_,π,hm.isAdmissible,hir,hπ,J.comp f,?_,?_,?_⟩
  · intro hz
    apply hf0
    apply LinearMap.ext
    intro y
    apply U.injective
    change (J.comp f) y = J 0
    rw [hz,LinearMap.zero_apply,map_zero]
  · rintro _ ⟨y,rfl⟩
    exact ⟨f y,hf y,rfl⟩
  · intro g y
    obtain ⟨x,hx'⟩ := NormalizedTwoCocycle.Extension.projection_surjective ((T) v)
      (Matrix.GeneralLinearGroup.map (e v).toRingHom g)
    change U (f (π (Matrix.GeneralLinearGroup.map (e v).toRingHom g) y)) =
      R (kpLinearPlaceMap K r v g) (U (f y))
    rw [← hx',← C.degreeOneAdelicEquiv_twisted v (e v) (he v).1 (heK v) g x hx',← hu]
    exact congrArg U (hfg x y)

/-- The inverse image of the ordinary cuspidal closure under a specified
unitary identification of the degree-one space with the linear space. -/
def degreeOneCuspidalSubspace (U : Lp ℂ 2 δ ≃ₗᵢ[ℂ] H) : A :=
  (cuspidalRealizationClosure K r S).comap (U.toLinearEquiv : Lp ℂ 2 δ →ₗ[ℂ] H)

include hχ hΩ he heK hmet in
/-- When the identification intertwines projection, every weak lift is
precisely the inverse image of the ordinary cuspidal closure. -/
theorem eq_degreeOneCuspidalSubspace (hs : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (U : Lp ℂ 2 δ ≃ₗᵢ[ℂ] H)
    (hu : ∀ (g : B) (x : Lp ℂ 2 δ), U (kpL2RightAction δ hδ g x) = R (C.degreeOneAdelicEquiv g) (U x))
    {X : A} (hx : C.IsWeakFixedCentreLift e S hδ Ω X) :
    X = C.degreeOneCuspidalSubspace S U := by
  unfold degreeOneCuspidalSubspace
  rw [← C.degreeOne_map_weakLift hδ Ω e S hχ hΩ he heK hmet hs U hu hx,
    Submodule.comap_map_eq_of_injective U.injective]

include hχ hΩ he heK hmet in
/-- In degree one all weak lifts in the given sector coincide, without
ellipticity assumptions on the competitors. -/
theorem degreeOne_weakLift_unique (hs : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hn : δ ≠ 0) [IsFiniteMeasure δ] {X Y : A}
    (hx : C.IsWeakFixedCentreLift e S hδ Ω X) (hy : C.IsWeakFixedCentreLift e S hδ Ω Y) : X = Y := by
  obtain ⟨U,hu⟩ := C.exists_degreeOne_intertwiner hδ hn
  have ht (g : B) (x : Lp ℂ 2 δ) : U.symm (kpL2RightAction δ hδ g x) =
      R (C.degreeOneAdelicEquiv g) (U.symm x) := by
    apply U.injective
    rw [LinearIsometryEquiv.apply_symm_apply,hu,LinearIsometryEquiv.apply_symm_apply]
  exact (C.eq_degreeOneCuspidalSubspace hδ Ω e S hχ hΩ he heK hmet hs U.symm ht hx).trans
    (C.eq_degreeOneCuspidalSubspace hδ Ω e S hχ hΩ he heK hmet hs U.symm ht hy).symm

include hχ hΩ he heK hmet in
/-- The degree-one fixed-centre correspondence at the finite places. -/
theorem uniqueFiniteLift_degreeOne (a b w : V) (hr : 0 < r)
    (hsplit : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hsph : IsCuspidalRealizationSphericalAtInfinity S)
    (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    (hsc : HasKPSupercuspidalSource a (e a) S)
    (hb : HasKPAuxiliaryDiscreteSeries b (e b) S) (hw : HasKPAuxiliaryDiscreteSeries w (e w) S)
    (hn : δ ≠ 0) (hf : IsFiniteMeasure δ) : C.HasUniqueFiniteLift hδ e S Ω a b := by
  have h := C.exists_liftAway_degreeOne hδ Ω e S a b w hr hsplit hsph hχ hΩ hab haw hbw he heK
    hmet hsc hb hw hn hf
  obtain ⟨X,hX⟩ := h b (Or.inl rfl)
  obtain ⟨Y,hY⟩ := h w (Or.inr rfl)
  have hu (Z : A) (hz : C.IsWeakFixedCentreLift e S hδ Ω Z) : Z = X :=
    C.degreeOne_weakLift_unique hδ Ω e S hχ hΩ he heK hmet hsplit hn hz hX.1
  refine ⟨X,hX.1.1,hX.1.2.1,?_,fun Z hi hz hw' _ _ => hu Z ⟨hi,hz,hw'⟩⟩
  intro v
  by_cases hv : v = b
  · subst v
    exact hu Y hY.1 ▸ hY.2.1 b hbw
  exact hX.2.1 v hv

end KPTraceCoverData
end Langlands.KazhdanPatterson
