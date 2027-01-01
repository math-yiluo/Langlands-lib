import Langlands.Covering.KazhdanPatterson.KPFixedCentreFiveExceptions
import Langlands.Covering.KazhdanPatterson.KPFixedCentreNonelliptic
import Langlands.Covering.KazhdanPatterson.KPTraceArchPowersProof

/-! # Nonelliptic exceptions and uniqueness for two auxiliary pairs -/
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

/-- Five subspaces with exact failures and local overlaps. Every failed
place is nonelliptic, despite admitting a nonzero elliptic star value. -/
def HasFiveNonellipticFailures (b w : P) (𝓑 : Set A) : Prop :=
  let J := {Z ∈ 𝓑 | ¬ (Ell) b Z ∧ ¬ (Ell) w Z ∧ C.HasExactExceptions hδ Ω e S {b,w} Z}
  ∃ X ∈ 𝓑, ¬ (Ell) b X ∧ C.HasExactExceptions hδ Ω e S {b} X ∧
  ∃ Y ∈ 𝓑, ¬ (Ell) w Y ∧ C.HasExactExceptions hδ Ω e S {w} Y ∧
  ∃ K₁ ∈ J, ∃ K₂ ∈ J, ∃ K₃ ∈ J,
    K₁ ≠ K₂ ∧ K₁ ≠ K₃ ∧ K₂ ≠ K₃ ∧ C.ShareLocalType hδ w K₁ Y ∧
    C.ShareLocalType hδ b K₂ X ∧ C.ShareLocalType hδ b K₃ K₁

/-- A full lift unique among the weak lifts elliptic at the given pair
implies the corresponding bound in any family. -/
theorem HasUniqueFiniteLift.atMostOne {a b : P} (h : C.HasUniqueFiniteLift hδ e S Ω a b)
    (𝓑 : Set A) : C.HasAtMostOneCompetitor e S hδ Ω a b 𝓑 := by
  obtain ⟨X,_,_,_,hu⟩ := h
  intro i j hi hj hia hja hib hjb
  exact Subtype.ext ((hu i hi.1 hi.2.1 hi.2.2 hia hib).trans (hu j hj.1 hj.2.1 hj.2.2 hja hjb).symm)

/-- Any family of weak lifts matching at `a` and elliptic at `b` is
subsingleton under the bound at `(a,b)`. In particular only finitely many
elliptic types occur at `b` in that family. -/
theorem HasAtMostOneCompetitor.finite_matching {a b : P} {𝓑 : Set A}
    (h : C.HasAtMostOneCompetitor e S hδ Ω a b 𝓑) (ha : HasKPAuxiliaryDiscreteSeries a (e a) S) :
    C.HasFiniteEllipticTypes b hδ
      {X ∈ 𝓑 | C.IsWeakFixedCentreLift e S hδ Ω X ∧ (L) a X ∧ (Ell) b X} := by
  refine ⟨fun _ hx => hx.2.2.2,fun R μ _ => Set.Finite.image _ (Set.Subsingleton.finite ?_)⟩
  rintro X ⟨hx,hwx,hax,hbx⟩ Y ⟨hy,hwy,hay,hby⟩
  exact congrArg Subtype.val (h ⟨X,hx⟩ ⟨Y,hy⟩ hwx hwy
    (C.elliptic_of_auxiliary_lift a hδ e S ha hax) (C.elliptic_of_auxiliary_lift a hδ e S ha hay) hbx hby)

/-- Exclude all elliptic failures at once using the two competitor bounds. -/
theorem HasFiveExceptionalMembers.nonelliptic {a b w : P} {𝓑 : Set A}
    (h : C.HasFiveExceptionalMembers hδ Ω e S b w 𝓑) (hab : b ≠ a) (haw : w ≠ a)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) S)
    (mb : C.HasAtMostOneCompetitor e S hδ Ω a b 𝓑)
    (mw : C.HasAtMostOneCompetitor e S hδ Ω a w 𝓑) :
    C.HasFiveNonellipticFailures hδ Ω e S b w 𝓑 := by
  let E := fun v => {X ∈ 𝓑 | C.IsWeakFixedCentreLift e S hδ Ω X ∧ (L) a X ∧ (Ell) v X}
  obtain ⟨X,hx,hxb,hX,Y,hy,hyw,hY,U,hu,V,hv,W,hw,hrest⟩ := h (E b) (E w)
    (mb.finite_matching C hδ Ω e S ha) (mw.finite_matching C hδ Ω e S ha)
  have ne (v : P) (T : Finset P) (ha' : a ∉ T) (Z : A) (hz : Z ∈ 𝓑) (hn : Z ∉ E v)
      (hZ : C.HasExactExceptions hδ Ω e S T Z) : ¬ (Ell) v Z := fun hel =>
    hn ⟨hz,⟨hZ.1,hZ.2.1,LiftsOutside.eventually C e S hδ hZ.2.2.1⟩,hZ.2.2.1 ⟨a,ha'⟩,hel⟩
  have ho : a ∉ ({b,w} : Finset P) := by simp [hab.symm,haw.symm]
  have dbl (Z : A) (hz : Z ∈ 𝓑 ∧ Z ∉ E b ∧ Z ∉ E w ∧ C.HasExactExceptions hδ Ω e S {b,w} Z) :
      Z ∈ 𝓑 ∧ ¬ (Ell) b Z ∧ ¬ (Ell) w Z ∧ C.HasExactExceptions hδ Ω e S {b,w} Z :=
    ⟨hz.1,ne b _ ho Z hz.1 hz.2.1 hz.2.2.2,ne w _ ho Z hz.1 hz.2.2.1 hz.2.2.2,hz.2.2.2⟩
  exact ⟨X,hx,ne b {b} (by simpa using hab.symm) X hx hxb hX,hX,
    Y,hy,ne w {w} (by simpa using haw.symm) Y hy hyw hY,hY,U,dbl U hu,V,dbl V hv,W,dbl W hw,hrest⟩

/-- With switching transfer and finite lifts, joint uniqueness is equivalent
to two bounds and the exclusion of five nonelliptic failures. The matched
powers are supplied by the archimedean theorem. -/
theorem jointUniqueFiniteLift_iff_no_five (a b w : P) (hr : 0 < r)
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
    C.HasUniqueFiniteLift hδ e S Ω a b ∧ C.HasUniqueFiniteLift hδ e S Ω a w ↔
      C.HasAtMostOneCompetitor e S hδ Ω a b 𝓑 ∧ C.HasAtMostOneCompetitor e S hδ Ω a w 𝓑 ∧
        ¬ C.HasFiveNonellipticFailures hδ Ω e S b w 𝓑 := by
  constructor
  · rintro ⟨ub,uw⟩
    refine ⟨ub.atMostOne C hδ Ω e S 𝓑,uw.atMostOne C hδ Ω e S 𝓑,?_⟩
    obtain ⟨Z,_,_,hZ,hu⟩ := ub
    rintro ⟨_,_,_,_,Y,_,_,hy,_⟩
    have heq := hu Y hy.1 hy.2.1 (LiftsOutside.eventually C e S hδ hy.2.2.1)
      (C.elliptic_of_auxiliary_lift a hδ e S ha (hy.2.2.1 ⟨a,by simpa using haw.symm⟩))
      (C.elliptic_of_auxiliary_lift b hδ e S hb (hy.2.2.1 ⟨b,by simpa using hbw⟩))
    exact (hy.2.2.2 w (by simp)).1 (heq.symm ▸ hZ w)
  rintro ⟨mb,mw,hno⟩
  have hpw := C.hasMatchedSourcePowers_of_archPowers hr ⟨S,hsplit⟩ hsph kpTraceArchPowers
  have h := C.lift_or_positivePairedCancellation hr ⟨S,hsplit⟩ hpw hχ hΩ a b w hab haw hbw
    e he heK hl hsc hb hw hm hδ hn hf 𝓑 hB ho hd
  rcases h with ⟨X,hx,hX⟩|hp
  · exact ⟨mb.uniqueFiniteLift C e S hδ 𝓑 ha hb hx hX hB ho hd,
      mw.uniqueFiniteLift C e S hδ 𝓑 ha hw hx hX hB ho hd⟩
  exact (hno ((hp.five C hδ Ω e S hbw hΩ.2.2.1 hl hb hw).nonelliptic C hδ Ω e S hab haw ha mb mw)).elim

end KPTraceCoverData
end Langlands.KazhdanPatterson
