import Langlands.Covering.KazhdanPatterson.KPFixedCentreOppositeFailure
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRankTwoRigidity
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTwistTransfer
import Langlands.Covering.KazhdanPatterson.KPMeticProductIrreducibilityReductionProof

/-! # From local elliptic rigidity to a single global competitor bound -/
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

/-- Local positive rational trace rigidity at `w` in every splitting
of the twisted finite-place cover. -/
def HasFiniteRayRigidity (w : P) : Prop :=
  ∀ R : LocalSplitData (projection ((Tw) w)),
    HasKPEllipticRayRigidity (kpFinitePlace_natCast_ne_zero w) ((κ) w) ((H) w) c R ((ε) w)

/-- The positive ray from a single failure already contradicts rigidity
at the third place. -/
theorem HasFiniteRayRigidity.no_opposite [IsFiniteMeasure δ] {w : P}
    (h : C.HasFiniteRayRigidity w) (hw : HasKPAuxiliaryDiscreteSeries w (e w) S)
    (b : P) (𝓑 : Set A) : ¬ C.HasOppositeFailure hδ Ω e S b w 𝓑 := by
  rintro ⟨Y,_,hy,hny,_,_,_,_,R,V,_,_,U,_,_,ρ,π,ht,hr⟩
  let := R.topology
  have := R.isTopologicalGroup
  have := R.t2Space
  have := R.locallyCompactSpace
  have := R.totallyDisconnectedSpace
  let : MeasurableSpace ((Tw) w).Extension := borel _
  have : BorelSpace ((Tw) w).Extension := ⟨rfl⟩
  obtain ⟨ν,hν,hr,_⟩ := hr
  obtain ⟨W,_,_,τ,ha,hi,his,_,hc,hg,_⟩ := C.exists_fixedCentreComponent w R Ω False
    (fun _ _ _ _ => True) inferInstance hy.1 hy.2.1 False.elim
  have hs : IsEssentiallySquareIntegrable π := by
    obtain ⟨Z,_,_,ξ,hξ,hir,hess⟩ := hw
    obtain ⟨f⟩ := hξ.nonempty_equiv (e w) ht.1 hir ht.2.2.2.2.1
    exact (isEssentiallySquareIntegrable_iff_of_equiv f).mp hess
  have hr' : HasKPPositiveRationalRay (kpEllipticPowerLocus ((Tw) w))
      (Character.distribution ν ρ ht.2.2.2.2.2.choose) (Character.distribution ν τ ha) := by
    rwa [← kpIsotypicCharacter_eq ν ha his hi]
  have hl := h R ν _ ρ π τ ht.2 hs hi ha hg hc hr'
  exact hny ⟨W,U,_,_,_,_,τ,π,his,⟨R,C.isHomeomorph_twisted w R,hl⟩,hs⟩

/-- Under local rigidity, switching and finite lifts, the bound on
competitors for the specified pair suffices for both existence and uniqueness. -/
theorem uniqueFiniteLift_iff_bound_of_rigidity (a b w : P) (hr : 0 < r)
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
    (hri : C.HasFiniteRayRigidity w) (hn : δ ≠ 0) (hf : IsFiniteMeasure δ) (𝓑 : Set A)
    (hB : ∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X)
    (ho : 𝓑.Pairwise (fun X Y => X ⟂ Y)) (hd : (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ)) :
    C.HasUniqueFiniteLift hδ e S Ω a b ↔ C.HasAtMostOneCompetitor e S hδ Ω a b 𝓑 := by
  rw [C.uniqueFiniteLift_iff_no_opposite hδ Ω e S a b w hr hsplit hsph hχ hΩ hab haw hbw
    he heK hl hsc ha hb hw hm hn hf 𝓑 hB ho hd]
  exact and_iff_left (hri.no_opposite C hδ Ω e S hw b 𝓑)

end General

section RankTwo
open JacquetLanglands GeneralLinear BaseChange Langlands.Analysis CharacterSeparation
open scoped _root_.InnerProductSpace
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "P" => Global.FinitePlace K

/-- At rank two and twist zero, discrete correspondence implies the
required rigidity at every finite place. -/
theorem HasFiniteRayRigidity.rankTwo (hm : KPMetaplecticCorrespondenceStatement) (w : P) :
    C.HasFiniteRayRigidity w := by
  let : CharZero (HeightOneSpectrum.adicAbv K w).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  intro R
  exact HasKPEllipticRayRigidity.rankTwo hm (primitiveRoots_finitePlaceCompletion_nonempty hζ w)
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

/-- In rank two with twist zero, assuming local discrete correspondence,
existence and uniqueness reduce to at most one competitor in a single
complete orthogonal family. -/
theorem uniqueFiniteLift_iff_bound_rankTwo (hm : KPMetaplecticCorrespondenceStatement)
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
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) S) (hb : HasKPAuxiliaryDiscreteSeries b (e b) S)
    (hw : HasKPAuxiliaryDiscreteSeries w (e w) S)
    (hn : δ ≠ 0) (hf : IsFiniteMeasure δ) (𝓑 : Set A)
    (hB : ∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction δ hδ) X)
    (ho : 𝓑.Pairwise (fun X Y => X ⟂ Y)) (hd : (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction δ hδ)) :
    C.HasUniqueFiniteLift hδ e S Ω a b ↔ C.HasAtMostOneCompetitor e S hδ Ω a b 𝓑 := by
  have hl := C.finiteCharacterLifts_of_irreducibleMetic e he heK S hmet (by decide : 0 < 1) hχ hΩ
    (kpIrreducibleMeticLocalComponentLift_of_correspondence hm)
  exact C.uniqueFiniteLift_iff_bound_of_rigidity hδ Ω e S a b w (by decide) hsplit hsph hχ hΩ
    hab haw hbw he heK hl hsc ha hb hw (HasSwitchingTransfer.rankTwo C _ a b w)
    (HasFiniteRayRigidity.rankTwo C hm w) hn hf 𝓑 hB ho hd

end RankTwo
end KPTraceCoverData
end Langlands.KazhdanPatterson
