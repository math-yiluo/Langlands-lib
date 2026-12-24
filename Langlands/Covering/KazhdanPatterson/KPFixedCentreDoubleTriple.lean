import Langlands.Covering.KazhdanPatterson.KPFixedCentreDoubleEscape

/-! # Two single exceptions and a double exception in one decomposition -/
set_option Elab.async false
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis HarmonicAnalysis.Distribution GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "P" => Global.FinitePlace K
local notation "G" => fun v => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "Tw" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "W" => fun v => NormalizedTwoCocycle.Extension ((Tw) v)
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology

variable [CompactSpace (AdeleQuotient K)]
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
  (e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (R : CuspidalOperatorRealization K r)
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)

local notation "Ell" => fun v : P => IsKPFinitePlaceEllipticComponent hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property δ hδ
local notation "Lift" => fun v : P => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e δ hδ R

open JacquetLanglands Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped _root_.InnerProductSpace
local notation "A" => Submodule ℂ (Lp ℂ 2 δ)
local notation "ι" => fun v : P => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs

/-- The only exception is `w`, where the member is nonelliptic but its
trace is proportional to the fixed target on elliptic powers. -/
def HasSingleRayException (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ) (w : P) (J : A) : Prop :=
  C.HasExactExceptions hδ Ω e R {w} J ∧ ¬ (Ell) w J ∧
  ∃ (D : LocalSplitData (projection ((Tw) w)))
    (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
    (ρ : Representation ℂ ((W) w) V) (τ : Representation ℂ ((G) w) U)
    (ht : C.IsFixedCentreTarget w e R D Ω ρ τ),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace ((W) w) := borel _
    haveI : BorelSpace ((W) w) := ⟨rfl⟩
    ∃ (ν : Measure ((W) w)) (_ : ν.IsHaarMeasure),
      HasKPTraceRay (kpEllipticPowerLocus ((Tw) w)) (Character.distribution ν ρ ht.2.2.2.2.2.choose)
        (kpIsotypicCharacter ν hδ ((ι) w) J)

/-- A sequence of weak lifts nonelliptic at both auxiliary test places.
One of these places has star values throughout. At another place, each
member misses the lift, with pairwise different isotypic characters. -/
def HasInfiniteDoubleTypes (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (a b w : P) (𝓑 : Set A) : Prop :=
  ∃ (Y : Finset P) (y v : P), (y = b ∨ y = w) ∧ v ≠ y ∧ a ∉ Y ∧
  ∃ (D : LocalSplitData (projection ((Tw) v))),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace ((W) v) := borel _
    haveI : BorelSpace ((W) v) := ⟨rfl⟩
    ∃ (ν : Measure ((W) v)) (_ : ν.IsHaarMeasure) (f : ℕ → A),
      (∀ k, f k ∈ 𝓑 ∧ C.IsWeakFixedCentreLift e R hδ Ω (f k) ∧ C.LiftsOutside e R hδ Y (f k) ∧
        ¬ (Ell) b (f k) ∧ ¬ (Ell) w (f k) ∧ C.HasEllipticStarComponent y Ω hδ (f k) ∧ ¬ (Lift) v (f k)) ∧
      Function.Injective (fun k => kpIsotypicCharacter ν hδ ((ι) v) (f k))

variable {a b w : Global.FinitePlace K} {𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))}

theorem HasInfiniteDoubleTypes.symm (h : C.HasInfiniteDoubleTypes e R hδ Ω a b w 𝓑) :
    C.HasInfiniteDoubleTypes e R hδ Ω a w b 𝓑 := by
  obtain ⟨Y,y,v,hy,hv,ha,D,ν,hν,f,hf,hi⟩ := h
  refine ⟨Y,y,v,hy.symm,hv,ha,D,ν,hν,f,?_,hi⟩
  intro k
  obtain ⟨hk,hw,ho,hb,hw',hs,hl⟩ := hf k
  exact ⟨hk,hw,ho,hw',hb,hs,hl⟩

theorem HasDoubleEscape.infinite (h : C.HasDoubleEscape e R hδ Ω a b w 𝓑)
    (hab : b ≠ a) (haw : w ≠ a) (hb : HasKPAuxiliaryDiscreteSeries b (e b) R)
    (hw : HasKPAuxiliaryDiscreteSeries w (e w) R) : C.HasInfiniteDoubleTypes e R hδ Ω a b w 𝓑 := by
  obtain ⟨S,ν,hν,D,f,⟨v,hv⟩,ha,hbw,hf,hi⟩ := h
  obtain ⟨y,hy,hy'⟩ : ∃ y, (y = b ∨ y = w) ∧ y ∉ D :=
    hbw.elim (fun h' => ⟨b,.inl rfl,h'⟩) (fun h' => ⟨w,.inr rfl,h'⟩)
  refine ⟨insert b (insert w D),y,v,hy,fun he => hy' (he ▸ hv),by simp [Ne.symm hab,Ne.symm haw,ha],
    S v,ν v,hν v,f,?_,hi v hv⟩
  intro k
  obtain ⟨hmem,hweak,_,hnb,hnw,hm⟩ := hf k
  refine ⟨hmem,hweak,?_,hnb,hnw,?_,?_⟩
  · rintro ⟨u,hu⟩
    simp only [Finset.mem_insert,not_or] at hu
    simpa only [ite_eq_right (not_or.mpr ⟨hu.1,hu.2.1⟩)] using (hm u).mp hu.2.2
  · simpa only [ite_eq_left hy] using (hm y).mp hy'
  · intro hl
    by_cases he : v = b ∨ v = w
    · rcases he with rfl | rfl
      · exact hnb (C.elliptic_of_auxiliary_lift _ hδ e R hb hl)
      · exact hnw (C.elliptic_of_auxiliary_lift _ hδ e R hw hl)
    exact (hm v).mpr (by simpa only [ite_eq_right he] using hl) hv

/-- When `b ≠ w`, the sequence case varies at `b`. Omitting at most one
term ensures simultaneous nonellipticity without losing injectivity. -/
theorem HasNonellipticAlternative.ray_or_infinite (h : C.HasNonellipticAlternative e R hδ Ω a b w 𝓑)
    (hbw : b ≠ w) (ha : HasKPAuxiliaryDiscreteSeries a (e a) R)
    (hm : C.HasAtMostOneCompetitor e R hδ Ω a w 𝓑) :
    (∃ J ∈ 𝓑, C.HasSingleRayException e R hδ Ω w J) ∨ C.HasInfiniteDoubleTypes e R hδ Ω a b w 𝓑 := by
  obtain ⟨S,V,gV,mV,U,gU,mU,ρ,τ,ht,ν,hν,h'⟩ := h
  rcases h' with ⟨J,hJ,_,he,_,hn,hr⟩ | ⟨Y,t,hY,_,_,f,hf,_,hp⟩
  · exact .inl ⟨J,hJ,he,hn,S w,V,gV,mV,U,gU,mU,ρ,τ,ht,ν w,hν w,hr⟩
  right
  have inj {i j : ℕ} (h' : f i = f j) : i = j := by
    by_contra ne
    exact hp b hbw (hf 0).1.2.2.2.1 ne (by rw [h'])
  have ea (i : ℕ) : (Ell) a (f i) := C.elliptic_of_auxiliary_lift _ hδ e R ha
    ((hf i).1.2.1.1.2 a (Finset.mem_singleton_self _))
  obtain ⟨N,hN⟩ : ∃ N : ℕ, ∀ k : ℕ, ¬ (Ell) w (f (N + k)) := by
    by_cases hex : ∃ i, (Ell) w (f i)
    · obtain ⟨i,hi⟩ := hex
      refine ⟨i+1,?_⟩
      intro k hk
      let j := i + 1 + k
      have he := hm ⟨f i,(hf i).1.1⟩ ⟨f j,(hf j).1.1⟩ (hf i).1.2.1.1.1 (hf j).1.2.1.1.1 (ea i) (ea j) hi hk
      have he' : i = i + 1 + k := inj (congrArg Subtype.val he)
      omega
    exact ⟨0,fun k hk => hex ⟨_,hk⟩⟩
  refine ⟨Y,w,b,.inr rfl,hbw,hY,S b,ν b,hν b,fun k => f (N + k),?_,?_⟩
  · intro k
    obtain ⟨⟨hj,hi,hb,hl,_⟩,ho⟩ := hf (N+k)
    exact ⟨hj,hi.1.1,fun v => ho v.val v.property,hb,hN k,hi.2 w (Finset.mem_singleton_self _),hl⟩
  · intro i j heq
    by_contra ne
    exact hp b hbw (hf 0).1.2.2.2.1 (show N + i ≠ N + j by omega) heq

variable (𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))) (hB : ∀ J ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) J)
  (ho : 𝓑.Pairwise (fun X Y => X ⟂ Y)) (hd : (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ))

include hB hd in
/-- Any full lift occurs up to equivalence in every complete family. -/
theorem full_in_family {Y : A} (hy : IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val Y)
    (hyz : HasKPCentralAction δ hδ Ω Y) (hyc : ∀ v, (Lift) v Y) :
    ∃ J ∈ 𝓑, IsKPL2UnitarilyEquivalent δ hδ J Y ∧ C.HasExactExceptions hδ Ω e R ∅ J := by
  obtain ⟨J,hw,hn⟩ : ∃ J ∈ 𝓑, ¬ Y ⟂ J := by
    by_contra! hn
    have hy' : Y ≤ (sSup 𝓑).topologicalClosure := by
      rw [hd]
      exact (le_sSup (s := {V | IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) V}) hy.2).trans
        (Submodule.le_topologicalClosure _)
    have hperp : Y ≤ (sSup 𝓑).topologicalClosureᗮ := by
      rw [Submodule.orthogonal_closure, sSup_eq_iSup', ← Submodule.iInf_orthogonal]
      exact le_iInf fun j => (hn j.val j.property).le
    exact hy.2.2.1 (eq_bot_iff.mpr ((le_inf hy' hperp).trans (Submodule.inf_orthogonal_eq_bot _).le))
  have hnorm : ∀ g (x : Lp ℂ 2 δ), ‖kpL2RightAction δ hδ g x‖ = ‖x‖ :=
    fun g x => (kpL2RightTranslate δ hδ g).norm_map x
  obtain ⟨u, hu⟩ := exists_linearIsometryEquiv_of_inner_ne_zero
    (kpL2RightAction δ hδ) hnorm hy.2 (hB J hw)
    (1 : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ) 1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (by
      by_contra! h
      apply hn
      exact fun y hy' => (Submodule.mem_orthogonal' J y).mpr fun x hx' => h y hy' x hx')
  have hu' : IsKPL2UnitarilyEquivalent δ hδ J Y := ⟨u,hu⟩
  have hg : IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val J := by
    refine ⟨?_,hB J hw⟩
    intro x hx' z
    obtain ⟨y, he⟩ := u.surjective ⟨x,hx'⟩
    have ht := hu (NormalizedTwoCocycle.Extension.inl C.datum.cocycle z) y ((C.ε.val z : ℂ) • y)
      (hy.1 y.property z).symm
    rw [map_smul,he] at ht
    exact ht.symm
  refine ⟨J,hw,hu',hg,hu'.centralAction hyz,?_,fun v hv => (Finset.notMem_empty v hv).elim⟩
  rintro ⟨v,_⟩
  obtain ⟨U,V,_,_,_,_,ρ,τ,his,hm,hs⟩ := hyc v
  exact ⟨U,V,_,_,_,_,ρ,τ,hu'.isotypic hy.2.1 his,hm,hs⟩

variable [IsFiniteMeasure δ]
include hB ho hd in
/-- Failure of the global conclusion forces either infinitely many types
among the doubly nonelliptic members or a triple with both single rays
and a doubly nonelliptic exact double exception. -/
theorem HasAtMostOneCompetitor.triple_or_infinite (hr : 0 < r)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R) (hs : IsCuspidalRealizationSphericalAtInfinity R)
    (hmet : ∀ v, IsKPIrreducibleMeticLocalComponent n R v (e v))
    (hpw : C.HasMatchedSourcePowers ⟨R,hR⟩) (hne : δ ≠ 0) (hχ : R.HasCentralCharacter χ)
    (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (hl : C.HasFiniteCharacterLifts e R Ω)
    (a b : P) (hab : b ≠ a) (hc : HasKPSupercuspidalSource a (e a) R)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) R) (hb : HasKPAuxiliaryDiscreteSeries b (e b) R)
    (w : P) (haw : w ≠ a) (hbw : b ≠ w) (hw : HasKPAuxiliaryDiscreteSeries w (e w) R)
    (hm : C.HasAtMostOneCompetitor e R hδ Ω a b 𝓑) (hm' : C.HasAtMostOneCompetitor e R hδ Ω a w 𝓑)
    (hn : ¬ C.HasUniqueFiniteLift hδ e R Ω a b) :
    ((∃ J ∈ 𝓑, C.HasSingleRayException e R hδ Ω b J) ∧
      (∃ J ∈ 𝓑, C.HasSingleRayException e R hδ Ω w J) ∧
      (∃ J ∈ 𝓑, C.HasExactExceptions hδ Ω e R {b,w} J ∧ ¬ (Ell) b J ∧ ¬ (Ell) w J)) ∨
      C.HasInfiniteDoubleTypes e R hδ Ω a b w 𝓑 := by
  apply or_iff_not_imp_right.mpr
  intro hfin
  have hn' : ¬ C.HasUniqueFiniteLift hδ e R Ω a w := by
    rintro ⟨Y,hy,hz,hl,_⟩
    obtain ⟨J,hj,_,he'⟩ := C.full_in_family e R hδ 𝓑 hB hd hy hz hl
    exact hn (hm.uniqueFiniteLift C e R hδ 𝓑 ha hb hj he' hB ho hd)
  have hw' := hm.nonelliptic C e R hδ 𝓑 hB ho hd hr he heK hR hs hmet hpw hne hχ hΩ hl a b hab hc ha hb hn w haw hw
  have hb' := hm'.nonelliptic C e R hδ 𝓑 hB ho hd hr he heK hR hs hmet hpw hne hχ hΩ hl a w haw hc ha hw hn' b hab hb
  have hd' := hm.double_escape C e R hδ 𝓑 hB ho hd hr he heK hR hs hmet hpw hne hχ hΩ hl a b hab hc ha hb w haw hbw hw hm' hn
  exact ⟨(HasNonellipticAlternative.ray_or_infinite C e R hδ hb' hbw.symm ha hm).resolve_right (fun h => hfin (HasInfiniteDoubleTypes.symm C e R hδ h)),
    (HasNonellipticAlternative.ray_or_infinite C e R hδ hw' hbw ha hm').resolve_right hfin,
    hd'.resolve_right fun h => hfin (HasDoubleEscape.infinite C e R hδ h hab haw hb hw)⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
