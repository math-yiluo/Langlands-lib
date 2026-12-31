import Langlands.Covering.KazhdanPatterson.KPFixedCentreDoubleNegative
import Langlands.Covering.KazhdanPatterson.KPFixedCentreIntegralPaired
import Langlands.Covering.KazhdanPatterson.KPFixedCentreExpansionBoundStatement

/-! # Covering the double exceptions by two sign conditions -/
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

/-- For each choice of local data one supported test detects `X` and gives
nonnegative real projections relative to `X` throughout `E`. -/
def HasNonnegativeTest (v : P) (X : A) (E : Set A) : Prop :=
  ∀ R : LocalSplitData (projection ((Tw) v)),
    letI := R.topology
    letI := R.isTopologicalGroup
    letI := R.t2Space
    letI := R.locallyCompactSpace
    letI := R.totallyDisconnectedSpace
    letI : MeasurableSpace ((Tw) v).Extension := borel _
    haveI : BorelSpace ((Tw) v).Extension := ⟨rfl⟩
    ∀ (μ : Measure ((Tw) v).Extension) [μ.IsHaarMeasure],
      let χ := kpIsotypicCharacter μ hδ ((ι) v)
      ∃ y : SchwartzBruhat ((Tw) v).Extension, Function.support y ⊆ kpEllipticPowerLocus ((Tw) v) ∧
        χ X y ≠ 0 ∧ ∀ Z ∈ E, 0 ≤ (χ Z y / χ X y).re

/-- Given a single exception at each place, cover the double exceptions
by two sets. At each place the reference is the single exception lifting
there. The two tests may be chosen independently. -/
def HasSignCover (b w : P) (𝓑 : Set A) : Prop :=
  ∀ X ∈ 𝓑, C.HasExactExceptions hδ Ω e S {b} X →
    ∀ Y ∈ 𝓑, C.HasExactExceptions hδ Ω e S {w} Y →
      ∃ E F' : Set A, {Z ∈ 𝓑 | C.HasExactExceptions hδ Ω e S {b,w} Z} ⊆ E ∪ F' ∧
        C.HasNonnegativeTest hδ b Y E ∧ C.HasNonnegativeTest hδ w X F'

/-- A finite family of elliptic types missing the reference lift can be
annihilated on the elliptic power locus. -/
theorem HasFiniteEllipticTypes.nonnegative {v : P} {X : A} {E : Set A}
    (h : C.HasFiniteEllipticTypes v hδ E) (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)
    (hl : C.HasFiniteCharacterLifts e S Ω) (hv : HasKPAuxiliaryDiscreteSeries v (e v) S)
    (hz : HasKPCentralAction δ hδ Ω X) (hx : (L) v X)
    (he : ∀ Z ∈ E, HasKPCentralAction δ hδ Ω Z ∧ ¬ (L) v Z) :
    C.HasNonnegativeTest hδ v X E := by
  intro R
  let := R.topology
  let := R.isTopologicalGroup
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.totallyDisconnectedSpace
  let : MeasurableSpace ((Tw) v).Extension := borel _
  have : BorelSpace ((Tw) v).Extension := ⟨rfl⟩
  intro μ hμ
  obtain ⟨D,V,_,_,U,_,_,ρ,π,ht⟩ := hl v
  have ht' : C.IsFixedCentreTarget v e S R Ω ρ π :=
    ⟨ht.1,ht.2.1,ht.2.2.change_split (kpLocalTopology_eq
      (C.isHomeomorph_twisted v D) (C.isHomeomorph_twisted v R))⟩
  have hs : IsEssentiallySquareIntegrable π := by
    obtain ⟨U',_,_,τ,hτ,hi,hc⟩ := hv
    obtain ⟨f⟩ := hτ.nonempty_equiv (e v) ht.1 hi ht.2.2.2.2.1
    exact (isEssentiallySquareIntegrable_iff_of_equiv f).mp hc
  have his := (C.globalLift_iff_target_isotypic v e S R Ω ρ π ht' hz).mp hx
  obtain ⟨y,hy,hn,hkill⟩ := h.avoiding C v hδ e S hu he R ρ π ht' hs μ
  refine ⟨y,hy,?_,fun Z hZ => by simp [hkill Z hZ]⟩
  rwa [kpIsotypicCharacter_eq μ ht'.2.2.2.2.2.choose his ht'.2.2.1]

/-- Each side of the cover needs finiteness and ellipticity at its own
place only. -/
theorem hasSignCover_of_finite (b w : P) (hbw : b ≠ w) (𝓑 : Set A)
    (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1) (hl : C.HasFiniteCharacterLifts e S Ω)
    (hb : HasKPAuxiliaryDiscreteSeries b (e b) S) (hw : HasKPAuxiliaryDiscreteSeries w (e w) S)
    (E F' : Set A) (hc : {Z ∈ 𝓑 | C.HasExactExceptions hδ Ω e S {b,w} Z} ⊆ E ∪ F')
    (he : C.HasFiniteEllipticTypes b hδ E) (hf : C.HasFiniteEllipticTypes w hδ F') :
    C.HasSignCover hδ Ω e S b w 𝓑 := by
  intro X _ hx Y _ hy
  let D := {Z ∈ 𝓑 | C.HasExactExceptions hδ Ω e S {b,w} Z}
  have he' : C.HasFiniteEllipticTypes b hδ (E ∩ D) :=
    ⟨fun Z hz => he.1 Z hz.1,fun R μ _ => (he.2 R μ).subset (Set.image_mono Set.inter_subset_left)⟩
  have hf' : C.HasFiniteEllipticTypes w hδ (F' ∩ D) :=
    ⟨fun Z hz => hf.1 Z hz.1,fun R μ _ => (hf.2 R μ).subset (Set.image_mono Set.inter_subset_left)⟩
  refine ⟨E ∩ D,F' ∩ D,fun Z hz => (hc hz).imp (fun h => ⟨h,hz⟩) (fun h => ⟨h,hz⟩),?_,?_⟩
  · exact he'.nonnegative C hδ Ω e S hu hl hb hy.2.1
      (hy.2.2.1 ⟨b,by simpa using hbw⟩) fun Z hz =>
        ⟨hz.2.2.2.1,(hz.2.2.2.2.2 b (by simp)).1⟩
  exact hf'.nonnegative C hδ Ω e S hu hl hw hx.2.1
    (hx.2.2.1 ⟨w,by simpa using hbw.symm⟩) fun Z hz =>
      ⟨hz.2.2.2.1,(hz.2.2.2.2.2 w (by simp)).1⟩

/-- A simultaneous negative term would belong to neither part of the cover.
Both star values come from the detecting tests themselves. -/
theorem HasSignCover.no_pairedCancellation [IsFiniteMeasure δ] {b w : P} {𝓑 : Set A}
    (h : C.HasSignCover hδ Ω e S b w 𝓑) : ¬ C.HasPairedCancellation hδ Ω e S b w 𝓑 := by
  rintro ⟨I,X,B,W,J,hX,_,_,hJ,i,_,hei,j,_,hej,R,R',hp⟩
  obtain ⟨E,F',hc,he,hf⟩ := h _ (X i).property hei _ (X j).property hej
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
  have hu := C.isotypic_integral_span hδ Ω b R (fun k => (X k).val) (fun k => (hX k).2) μ
  have hs : HasKPTraceSeparation χ := by
    apply hasKPTraceSeparation_of_models μ
    intro k hk
    obtain ⟨V,_,_,π,hπ,ht,hir⟩ := exists_isotypic_of_character_ne_zero μ hk
    exact ⟨V,_,_,π,hπ,hir,kpIsotypicCharacter_eq μ hπ ht hir⟩
  have hs' : HasKPTraceSeparation ψ := by
    apply hasKPTraceSeparation_of_models ν
    intro k hk
    obtain ⟨V,_,_,π,hπ,ht,hir⟩ := exists_isotypic_of_character_ne_zero ν hk
    exact ⟨V,_,_,π,hπ,hir,kpIsotypicCharacter_eq ν hπ ht hir⟩
  obtain ⟨y,hy,hy',hE⟩ := he R μ
  obtain ⟨t,ht,ht',hF⟩ := hf R' ν
  obtain ⟨k,hk,hn,hn'⟩ := hp.double_negative hu hs hs' hy hy' ht ht'
  have hbk : χ k y ≠ 0 := by intro heq; simp [χ] at heq; simp [heq] at hn
  have hwk : ψ k t ≠ 0 := by intro heq; simp [ψ] at heq; simp [heq] at hn'
  have hex : C.HasExactExceptions hδ Ω e S {b,w} (X k).val := by
    refine ⟨(hX k).1,(hX k).2,(hJ k hk).1,?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with hv|hv
    · rw [hv]
      exact ⟨(hJ k hk).2.1,C.star_of_isotypic_test hδ b R (hX k).1 (hX k).2 μ y hy hbk⟩
    rw [Finset.mem_singleton.mp hv]
    exact ⟨(hJ k hk).2.2,C.star_of_isotypic_test hδ w R' (hX k).1 (hX k).2 ν t ht hwk⟩
  exact (hc ⟨(X k).property,hex⟩).elim (fun h => hn.not_ge (hE _ h)) (fun h => hn'.not_ge (hF _ h))

/-- Among complete orthogonal families it suffices to find one with
isolation and a sign cover for the double exceptions. -/
theorem uniqueFiniteLift_iff_signCover (a b w : P) (hr : 0 < r)
    (hsplit : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hpw : C.HasMatchedSourcePowers ⟨S,hsplit⟩)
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
    (hn : δ ≠ 0) (hf : IsFiniteMeasure δ) :
    C.HasUniqueFiniteLift hδ e S Ω a b ↔
      ∃ 𝓑 : Set A, (∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X) ∧
        𝓑.Pairwise (fun X Y => X ⟂ Y) ∧ (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ) ∧
        C.HasLiftIsolation hδ Ω e S a b 𝓑 ∧ C.HasSignCover hδ Ω e S b w 𝓑 := by
  have equiv := C.uniqueFiniteLift_iff_pairedControl hδ Ω e S a b w hr hsplit hpw hχ hΩ hab haw hbw
    he heK hl hsc ha hb hw hm hn hf
  constructor
  · intro hu
    obtain ⟨𝓑,hB,ho,hd,hi,_⟩ := equiv.mp hu
    refine ⟨𝓑,hB,ho,hd,hi,?_⟩
    obtain ⟨Y,_,_,hlY,huY⟩ := hu
    rintro _ _ _ Z _ ⟨hj,hz,hout,hfail⟩
    have la := hout ⟨a,by simpa using haw.symm⟩
    have lb := hout ⟨b,by simpa using hbw⟩
    have heq := huY Z hj hz (LiftsOutside.eventually C e S hδ hout)
      (C.elliptic_of_auxiliary_lift a hδ e S ha la) (C.elliptic_of_auxiliary_lift b hδ e S hb lb)
    exact ((hfail w (Finset.mem_singleton_self _)).1 (heq.symm ▸ hlY w)).elim
  rintro ⟨𝓑,hB,ho,hd,hi,hc⟩
  exact equiv.mpr ⟨𝓑,hB,ho,hd,hi,hc.no_pairedCancellation C hδ Ω e S⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
