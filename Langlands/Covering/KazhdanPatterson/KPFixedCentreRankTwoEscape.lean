import Langlands.Covering.KazhdanPatterson.KPFixedCentreRankTwoCoveredSign
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRankTwoGlobal

/-! # An escaping sequence of exact one-place exceptions -/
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
section General
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
private local instance (v : Global.FinitePlace K) : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  Fintype.ofFinite _
open JacquetLanglands GeneralLinear BaseChange Langlands.Analysis CharacterSeparation
open scoped _root_.InnerProductSpace
local notation "P" => Global.FinitePlace K
local notation "Tw" => fun v : P => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
  (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K r)
local notation "A" => Submodule ℂ (Lp ℂ 2 δ)
local notation "κ" => fun v : P => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "H" => fun v : P => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "ε" => fun v : P => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property

local notation "ι" => fun v : P => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs

/-- Sign tests for every splitting at the given finite place. -/
def HasFiniteSignTests (w : P) : Prop :=
  ∀ R : LocalSplitData (projection ((Tw) w)),
    HasKPEllipticSignTests (kpFinitePlace_natCast_ne_zero w) ((κ) w) ((H) w) c R ((ε) w)

/-- All members lift away from `w` and fail at `w` with a nonzero elliptic
star value. Their distinct characters eventually vanish on each fixed test,
including tests without any support restriction. -/
def HasEscapingSingleTypes (w : P) (𝓑 : Set A) : Prop :=
  ∃ R : LocalSplitData (projection ((Tw) w)),
    letI := R.topology
    haveI := R.isTopologicalGroup
    haveI := R.t2Space
    haveI := R.locallyCompactSpace
    haveI := R.totallyDisconnectedSpace
    letI : MeasurableSpace ((Tw) w).Extension := borel _
    haveI : BorelSpace ((Tw) w).Extension := ⟨rfl⟩
    ∃ (ν : Measure ((Tw) w).Extension) (_ : ν.IsHaarMeasure) (Y : ℕ → 𝓑),
      let ψ := fun k => kpIsotypicCharacter ν hδ ((ι) w) (Y k).val
      (∀ k, C.HasExactExceptions hδ Ω e S {w} (Y k).val) ∧ Function.Injective ψ ∧
      (∀ k, ∃ t : SchwartzBruhat ((Tw) w).Extension,
        Function.support t ⊆ kpEllipticPowerLocus ((Tw) w) ∧ ψ k t ≠ 0) ∧
      ∀ t, (Function.support (fun k => ψ k t)).Finite

/-- The positive sum gives a visible single exception outside each finite
list of characters. Keep one representative of each of infinitely many
such characters and retain local finiteness on all tests. -/
theorem HasPositivePairedCancellation.escaping [IsFiniteMeasure δ] {b w : P} {𝓑 : Set A}
    (h : C.HasPositivePairedCancellation hδ Ω e S b w 𝓑) (hbw : b ≠ w)
    (hl : C.HasFiniteCharacterLifts e S Ω) (hw : HasKPAuxiliaryDiscreteSeries w (e w) S)
    (hsg : C.HasFiniteSignTests w) : C.HasEscapingSingleTypes hδ Ω e S w 𝓑 := by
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
  have lu := (hB u hu').1 ⟨w,by simpa using hbw.symm⟩
  obtain ⟨D,V,_,_,U,_,_,ρ,π,hρ⟩ := hl w
  have hρ' : C.IsFixedCentreTarget w e S R' Ω ρ π :=
    ⟨hρ.1,hρ.2.1,hρ.2.2.change_split (kpLocalTopology_eq
      (C.isHomeomorph_twisted w D) (C.isHomeomorph_twisted w R'))⟩
  have his := (C.globalLift_iff_target_isotypic w e S R' Ω ρ π hρ' (hX u).2).mp lu
  have heq : ψ u = Character.distribution ν ρ hρ'.2.2.2.2.2.choose :=
    kpIsotypicCharacter_eq ν hρ'.2.2.2.2.2.choose his hρ'.2.2.1
  have hs : IsEssentiallySquareIntegrable π := by
    obtain ⟨Z,_,_,ξ,hξ,hir,hess⟩ := hw
    obtain ⟨f⟩ := hξ.nonempty_equiv (e w) hρ'.1 hir hρ'.2.2.2.2.1
    exact (isEssentiallySquareIntegrable_iff_of_equiv f).mp hess
  let T := {i ∈ W | ∃ t : SchwartzBruhat ((Tw) w).Extension,
    Function.support t ⊆ kpEllipticPowerLocus ((Tw) w) ∧ ψ i t ≠ 0}
  let P' := ψ '' T
  have hP : P'.Infinite := by
    intro hfin
    let : Fintype P' := hfin.fintype
    have h := hsg R' ν _ ρ π hρ'.2 hs (fun i : P' => i.val)
    obtain ⟨g,hg,hg1,hg0⟩ := h (by
      rintro ⟨p,i,hi,rfl⟩
      obtain ⟨Z,_,_,τ,ha,hir,hτ,_,hc,hgen,_⟩ := C.exists_fixedCentreComponent w R' Ω False
        (fun _ _ _ _ => True) inferInstance (hX i).1 (hX i).2 False.elim
      exact ⟨Z,_,_,τ,ha,hir,hgen,hc,fun hh => (hW i hi.1).2
        ⟨Z,U,_,_,_,_,τ,π,hτ,hρ'.1,⟨R',C.isHomeomorph_twisted w R',hh⟩⟩,
        (kpIsotypicCharacter_eq ν ha hτ hir).symm⟩)
    have hg' : ψ u g = 1 := by rw [heq,hg1]
    obtain ⟨_,⟨⟨y,hy,hy'⟩,_⟩,_⟩ := hp.1.2
    obtain ⟨i,hi,hpos⟩ := (hp.singles hy hy' hg (hg'.trans_ne one_ne_zero)).2
    change 0 < (ψ i g / ψ u g).re at hpos
    rw [hg',div_one] at hpos
    have hi' : ψ i g ≠ 0 := by intro hz; simp [hz] at hpos
    exact hpos.not_ge (hg0 ⟨ψ i,i,⟨hi,g,hg,hi'⟩,rfl⟩)
  have : Infinite P' := Set.infinite_coe_iff.mpr hP
  let j := Infinite.natEmbedding P'
  choose k hk he using fun m : ℕ => (show ∃ i ∈ T, ψ i = (j m).val from (j m).property)
  have hinj : Function.Injective (fun m => ψ (k m)) := by
    intro x y hxy
    exact j.injective (Subtype.ext ((he x).symm.trans (hxy.trans (he y))))
  refine ⟨R',ν,hν,fun m => X (k m),?_,hinj,fun m => (hk m).2,?_⟩
  · intro m
    obtain ⟨hi,t,ht,ht'⟩ := hk m
    refine ⟨(hX _).1,(hX _).2,(hW _ hi).1,fun x hx => ?_⟩
    rw [Finset.mem_singleton.mp hx]
    exact ⟨(hW _ hi).2,C.star_of_isotypic_test hδ w R' (hX _).1 (hX _).2 ν t ht ht'⟩
  intro t
  obtain ⟨_,_,hf⟩ := hp.1.1
  have hki : Function.Injective k := fun _ _ h => hinj (congrArg ψ h)
  refine ((hf t).1.preimage hki.injOn).subset ?_
  intro m hm
  change W.indicator (fun i => ψ i t) (k m) ≠ 0
  rw [Set.indicator_of_mem (hk m).1]
  exact hm

end General

section RankTwo
open JacquetLanglands GeneralLinear BaseChange Langlands.Analysis CharacterSeparation
open scoped _root_.InnerProductSpace
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "P" => Global.FinitePlace K

/-- Sign tests at all finite places under discrete correspondence in
rank two with twist zero. -/
theorem HasFiniteSignTests.rankTwo (hm : KPMetaplecticCorrespondenceStatement) (w : P) :
    C.HasFiniteSignTests w := by
  let : CharZero (HeightOneSpectrum.adicAbv K w).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  intro R
  exact HasKPEllipticSignTests.rankTwo hm (primitiveRoots_finitePlaceCompletion_nonempty hζ w)
    (kpFinitePlace_natCast_ne_zero w) (kpFinitePlace_rootsOfUnity_pow w)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ w) (Or.inr rfl) (C.hc (.inl w))
    (kpFinitePlaceKernelCharacter hζ w C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ w C.ρ C.hcoeff)
    R (kpFinitePlaceCoefficientCharacter hζ w C.ε.val C.ε.property)

variable [CompactSpace (AdeleQuotient K)]
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
  (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K 1)
local notation "A" => Submodule ℂ (Lp ℂ 2 δ)

/-- In rank two with twist zero and discrete local correspondence, either
there is a full member or there are escaping sequences at both auxiliary
places separately. No global multiplicity bound is assumed. -/
theorem lift_or_escapingSingleTypes_rankTwo (hm : KPMetaplecticCorrespondenceStatement)
    (a b w : P)
    (hsplit : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hsph : IsCuspidalRealizationSphericalAtInfinity S)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} (hχ : S.HasCentralCharacter χ)
    (hΩ : letI := C.topology; IsKPCompatibleCentralCharacter hζ 0 C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion x)
    (hmet : ∀ v, IsKPIrreducibleMeticLocalComponent n S v (e v))
    (hsc : HasKPSupercuspidalSource a (e a) S)
    (hb : HasKPAuxiliaryDiscreteSeries b (e b) S)
    (hw : HasKPAuxiliaryDiscreteSeries w (e w) S)
    (hn : δ ≠ 0) (hf : IsFiniteMeasure δ) (𝓑 : Set A)
    (hB : ∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X)
    (ho : 𝓑.Pairwise (fun X Y => X ⟂ Y)) (hd : (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ)) :
    (∃ X ∈ 𝓑, C.HasExactExceptions hδ Ω e S ∅ X) ∨
      (C.HasEscapingSingleTypes hδ Ω e S b 𝓑 ∧ C.HasEscapingSingleTypes hδ Ω e S w 𝓑) := by
  have hl := C.finiteCharacterLifts_of_irreducibleMetic e he heK S hmet (by decide : 0 < 1) hχ hΩ
    (kpIrreducibleMeticLocalComponentLift_of_correspondence hm)
  have hpw := C.hasMatchedSourcePowers_of_archPowers (by decide : 0 < 1) ⟨S,hsplit⟩ hsph kpTraceArchPowers
  rcases C.lift_or_positivePairedCancellation (by decide) ⟨S,hsplit⟩ hpw hχ hΩ a b w hab haw hbw
    e he heK hl hsc hb hw (HasSwitchingTransfer.rankTwo C _ a b w) hδ hn hf 𝓑 hB ho hd with h|hw'
  · exact Or.inl h
  rcases C.lift_or_positivePairedCancellation (by decide) ⟨S,hsplit⟩ hpw hχ hΩ a w b haw hab hbw.symm
    e he heK hl hsc hw hb (HasSwitchingTransfer.rankTwo C _ a w b) hδ hn hf 𝓑 hB ho hd with h|hb'
  · exact Or.inl h
  exact Or.inr ⟨hb'.escaping C hδ Ω e S hbw.symm hl hb (HasFiniteSignTests.rankTwo C hm b),
    hw'.escaping C hδ Ω e S hbw hl hw (HasFiniteSignTests.rankTwo C hm w)⟩

end RankTwo
end KPTraceCoverData
end Langlands.KazhdanPatterson
