import Langlands.Covering.KazhdanPatterson.KPFixedCentreFiveNonelliptic
import Langlands.Covering.KazhdanPatterson.KPFixedCentreIntegralPaired
import Langlands.Covering.KazhdanPatterson.KPFixedCentreIntegralException
import Langlands.Covering.KazhdanPatterson.KPFixedCentreOppositeRays

/-! # A one-pair criterion from opposite character multiples at a third place -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis Hecke
open Classification (HasScalarCharacter)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
open KTheory Global NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
private local instance (v : Global.FinitePlace K) : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  Fintype.ofFinite _
open JacquetLanglands GeneralLinear BaseChange Langlands.Analysis CharacterSeparation
open scoped _root_.InnerProductSpace
local notation "P" => Global.FinitePlace K
local notation "Tw" => fun v : P => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "ι" => fun v : P => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
  (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K r)
local notation "L" => fun v : P => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e δ hδ S
local notation "A" => Submodule ℂ (Lp ℂ 2 δ)
local notation "F" => fun v : P => (HeightOneSpectrum.adicAbv K v).Completion
private local instance (v : P) : CharZero ((F) v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

local notation "Ell" => fun v : P => IsKPFinitePlaceEllipticComponent hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property δ hδ

local notation "G" => fun v : P => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion

/-- The member missing `w` has positive rational trace ratio there. The
members missing both places in a single class at `b` give an integral
relation with the very same target at `w`. -/
def HasOppositeFailure (b w : P) (𝓑 : Set A) : Prop :=
  ∃ Y ∈ 𝓑, C.HasExactExceptions hδ Ω e S {w} Y ∧ ¬ (Ell) w Y ∧
  ∃ X ∈ 𝓑, C.HasExactExceptions hδ Ω e S {b} X ∧ ¬ (Ell) b X ∧
  ∃ (R : LocalSplitData (projection ((Tw) w)))
    (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
    (ρ : Representation ℂ ((Tw) w).Extension V) (π : Representation ℂ ((G) w) U)
    (ht : C.IsFixedCentreTarget w e S R Ω ρ π),
    letI := R.topology
    haveI := R.isTopologicalGroup
    haveI := R.t2Space
    haveI := R.locallyCompactSpace
    haveI := R.totallyDisconnectedSpace
    letI : MeasurableSpace ((Tw) w).Extension := borel _
    haveI : BorelSpace ((Tw) w).Extension := ⟨rfl⟩
    ∃ (ν : Measure ((Tw) w).Extension) (_ : ν.IsHaarMeasure),
      let q := Character.distribution ν ρ ht.2.2.2.2.2.choose
      let ψ := kpIsotypicCharacter ν hδ ((ι) w)
      let E := {Z ∈ C.doubleExceptions hδ Ω e S b w 𝓑 X | ¬ (Ell) b Z}
      HasKPPositiveRationalRay (kpEllipticPowerLocus ((Tw) w)) q (ψ Y) ∧
        HasKPIntegralRelation (kpEllipticPowerLocus ((Tw) w)) q (ψ '' E)

/-- A bound at `a,b` alone identifies all copies missing just `w`,
so the sign of the sum at `w` descends to a single subspace. -/
theorem HasPositivePairedCancellation.opposite [IsFiniteMeasure δ] {a b w : P} {𝓑 : Set A}
    (h : C.HasPositivePairedCancellation hδ Ω e S b w 𝓑)
    (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w) (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)
    (hl : C.HasFiniteCharacterLifts e S Ω) (ha : HasKPAuxiliaryDiscreteSeries a (e a) S)
    (hb : HasKPAuxiliaryDiscreteSeries b (e b) S) (hw : HasKPAuxiliaryDiscreteSeries w (e w) S)
    (mb : C.HasAtMostOneCompetitor e S hδ Ω a b 𝓑) :
    C.HasOppositeFailure hδ Ω e S b w 𝓑 := by
  obtain ⟨I,X,B,W,J,hX,hB,hW,hJ,u,hu',v,hv',R,R',hp⟩ := h
  let := R.topology
  let := R.isTopologicalGroup
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.totallyDisconnectedSpace
  let : MeasurableSpace ((Tw) b).Extension := borel _
  have : BorelSpace ((Tw) b).Extension := ⟨rfl⟩
  let := R'.topology
  let := R'.isTopologicalGroup
  let := R'.t2Space
  let := R'.locallyCompactSpace
  let := R'.totallyDisconnectedSpace
  let : MeasurableSpace ((Tw) w).Extension := borel _
  have : BorelSpace ((Tw) w).Extension := ⟨rfl⟩
  obtain ⟨μ,hμ,ν,hν,hp⟩ := hp
  let χ := fun k => kpIsotypicCharacter μ hδ ((ι) b) (X k).val
  let ψ := fun k => kpIsotypicCharacter ν hδ ((ι) w) (X k).val
  have hs : HasKPTraceSeparation χ := by
    apply hasKPTraceSeparation_of_models μ
    intro k hk
    obtain ⟨V,_,_,π,hπ,ht,hir⟩ := exists_isotypic_of_character_ne_zero μ hk
    exact ⟨V,_,_,π,hπ,hir,kpIsotypicCharacter_eq μ hπ ht hir⟩
  have lv := (hW v hv').1 ⟨b,by simpa using hbw⟩
  have lu := (hB u hu').1 ⟨w,by simpa using hbw.symm⟩
  have unique (k : I) (T : Finset P) (hT : a ∉ T) (ho : C.LiftsOutside e S hδ T (X k).val)
      (he : (Ell) b (X k).val) : X k = X v := by
    apply mb (X k) (X v) ⟨(hX k).1,(hX k).2,LiftsOutside.eventually C e S hδ ho⟩
      ⟨(hX v).1,(hX v).2,LiftsOutside.eventually C e S hδ (hW v hv').1⟩
      (C.elliptic_of_auxiliary_lift a hδ e S ha (ho ⟨a,hT⟩))
      (C.elliptic_of_auxiliary_lift a hδ e S ha ((hW v hv').1 ⟨a,by simpa using haw.symm⟩))
      he (C.elliptic_of_auxiliary_lift b hδ e S hb lv)
  have same (k : I) (hk : k ∈ W) : ψ k = ψ v := by
    have he := unique k {w} (by simpa using haw.symm) (hW k hk).1
      (C.elliptic_of_auxiliary_lift b hδ e S hb ((hW k hk).1 ⟨b,by simpa using hbw⟩))
    exact congrArg (fun z : 𝓑 => kpIsotypicCharacter ν hδ ((ι) w) z.val) he
  have hi := C.isotypic_integral_span hδ Ω b R (fun k => (X k).val) (fun k => (hX k).2) μ
  obtain ⟨_,hr⟩ := hp.single_ray hi hv' same
  obtain ⟨t,ht,ht'⟩ := hr.1
  obtain ⟨_,⟨⟨y,hy,hy'⟩,_⟩,_⟩ := hp.1.2
  obtain ⟨i,hi',hpi⟩ := (hp.singles hy hy' ht ht').1
  have hni : χ i y ≠ 0 := by intro he; simp [show (kpIsotypicCharacter μ hδ ((ι) b) (X i).val) y = 0 from he] at hpi
  have hnv : ψ v t ≠ 0 := by
    obtain ⟨c,hc,he⟩ := hr.2
    exact (he t ht).trans_ne (mul_ne_zero (by exact_mod_cast hc.ne') ht')
  have hv : C.HasExactExceptions hδ Ω e S {w} (X v).val := by
    refine ⟨(hX v).1,(hX v).2,(hW v hv').1,fun x hx => ?_⟩
    rw [Finset.mem_singleton.mp hx]
    exact ⟨(hW v hv').2,C.star_of_isotypic_test hδ w R' (hX v).1 (hX v).2 ν t ht hnv⟩
  have hbi : C.HasExactExceptions hδ Ω e S {b} (X i).val := by
    refine ⟨(hX i).1,(hX i).2,(hB i hi').1,fun x hx => ?_⟩
    rw [Finset.mem_singleton.mp hx]
    exact ⟨(hB i hi').2,C.star_of_isotypic_test hδ b R (hX i).1 (hX i).2 μ y hy hni⟩
  have nei : ¬ (Ell) b (X i).val := by
    intro he
    exact (hB i hi').2 ((unique i {b} (by simpa using hab.symm) (hB i hi').1 he).symm ▸ lv)
  obtain ⟨D,V,_,_,U,_,_,ρ,π,hρ⟩ := hl w
  have hρ' : C.IsFixedCentreTarget w e S R' Ω ρ π :=
    ⟨hρ.1,hρ.2.1,hρ.2.2.change_split (kpLocalTopology_eq
      (C.isHomeomorph_twisted w D) (C.isHomeomorph_twisted w R'))⟩
  have his := (C.globalLift_iff_target_isotypic w e S R' Ω ρ π hρ' (hX u).2).mp lu
  have heq : ψ u = Character.distribution ν ρ hρ'.2.2.2.2.2.choose :=
    kpIsotypicCharacter_eq ν hρ'.2.2.2.2.2.choose his hρ'.2.2.1
  change HasKPPositiveRationalRay (kpEllipticPowerLocus ((Tw) w)) (ψ u) (ψ v) at hr
  rw [heq] at hr
  have nev : ¬ (Ell) w (X v).val := by
    intro he
    obtain ⟨hd,c,hc,hr'⟩ := hr
    exact (hW v hv').2 (C.lift_of_elliptic_ray e S hδ w hu hw (hX v).2 he R' ρ π hρ' ν
      ⟨hd,(c : ℂ),by exact_mod_cast hc.ne',hr'⟩)
  refine ⟨(X v).val,(X v).property,hv,nev,(X i).val,(X i).property,hbi,nei,
    R',V,_,_,U,_,_,ρ,π,hρ',ν,hν,hr,?_⟩
  change HasKPIntegralRelation _ (Character.distribution ν ρ hρ'.2.2.2.2.2.choose) _
  rw [← heq]
  have hr' : HasKPPairedTrace (kpEllipticPowerLocus ((Tw) w)) (kpEllipticPowerLocus ((Tw) b))
      (ψ u) (χ v) ψ χ W B J := ⟨hp.1.2,hp.1.1⟩
  apply hr'.integral_in_class hs hi' hy hni
  rintro k hk he ⟨z,hz,hn⟩
  obtain ⟨ho,hnb,hnw⟩ := hJ k hk
  have hn' : χ k y ≠ 0 := by rwa [he]
  have hne : ¬ (Ell) b (X k).val := by
    intro hel
    exact hnb ((unique k {b,w} (by simp [hab.symm,haw.symm]) ho hel).symm ▸ lv)
  have hshare := C.shareLocalType_of_character_eq hδ b R μ
    (X := (X i).val) (Y := (X k).val) (by intro he'; exact hni (by change kpIsotypicCharacter μ hδ ((ι) b) (X i).val y = 0; rw [he']; rfl)) he.symm
  refine ⟨(X k).val,⟨⟨(X k).property,⟨(hX k).1,(hX k).2,ho,?_⟩,hshare⟩,hne⟩,rfl⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with hx|hx
  · rw [hx]
    exact ⟨hnb,C.star_of_isotypic_test hδ b R (hX k).1 (hX k).2 μ y hy hn'⟩
  rw [Finset.mem_singleton.mp hx]
  exact ⟨hnw,C.star_of_isotypic_test hδ w R' (hX k).1 (hX k).2 ν z hz hn⟩

/-- Characterize the unique finite lift for one auxiliary pair. -/
theorem uniqueFiniteLift_iff_no_opposite (a b w : P) (hr : 0 < r)
    (hsplit : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hsph : IsCuspidalRealizationSphericalAtInfinity S)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} (hχ : S.HasCentralCharacter χ)
    (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion x)
    (hl : C.HasFiniteCharacterLifts e S Ω)
    (hsc : HasKPSupercuspidalSource a (e a) S)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) S) (hb : HasKPAuxiliaryDiscreteSeries b (e b) S)
    (hw : HasKPAuxiliaryDiscreteSeries w (e w) S) (hm : C.HasSwitchingTransfer ⟨S,hsplit⟩ a b w)
    (hn : δ ≠ 0) (hf : IsFiniteMeasure δ) (𝓑 : Set A)
    (hB : ∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X)
    (ho : 𝓑.Pairwise (fun X Y => X ⟂ Y)) (hd : (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ)) :
    C.HasUniqueFiniteLift hδ e S Ω a b ↔ C.HasAtMostOneCompetitor e S hδ Ω a b 𝓑 ∧
      ¬ C.HasOppositeFailure hδ Ω e S b w 𝓑 := by
  constructor
  · intro ub
    refine ⟨ub.atMostOne C hδ Ω e S 𝓑,?_⟩
    obtain ⟨Z,_,_,hZ,hu⟩ := ub
    rintro ⟨Y,_,hy,_⟩
    have heq := hu Y hy.1 hy.2.1 (LiftsOutside.eventually C e S hδ hy.2.2.1)
      (C.elliptic_of_auxiliary_lift a hδ e S ha (hy.2.2.1 ⟨a,by simpa using haw.symm⟩))
      (C.elliptic_of_auxiliary_lift b hδ e S hb (hy.2.2.1 ⟨b,by simpa using hbw⟩))
    exact (hy.2.2.2 w (by simp)).1 (heq.symm ▸ hZ w)
  rintro ⟨mb,hno⟩
  have hpw := C.hasMatchedSourcePowers_of_archPowers hr ⟨S,hsplit⟩ hsph kpTraceArchPowers
  have h := C.lift_or_positivePairedCancellation hr ⟨S,hsplit⟩ hpw hχ hΩ a b w hab haw hbw
    e he heK hl hsc hb hw hm hδ hn hf 𝓑 hB ho hd
  rcases h with ⟨X,hx,hX⟩|hp
  · exact mb.uniqueFiniteLift C e S hδ 𝓑 ha hb hx hX hB ho hd
  exact (hno (hp.opposite C hδ Ω e S hab haw hbw hΩ.2.2.1 hl ha hb hw mb)).elim

end KPTraceCoverData
end Langlands.KazhdanPatterson
