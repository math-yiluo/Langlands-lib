import Langlands.Covering.KazhdanPatterson.KPTameLiftLine
import Langlands.Covering.KazhdanPatterson.KPTraceTest
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.CuspidalSupport.GroupTransport

/-! # Outside fixed lines in the restricted product coordinates -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Transport

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
  {G H : Type} [Group G] [Group H] {X : Submodule ℂ (Lp ℂ 2 ν)}

/-- Change the group coordinate of an isotypic realization, leaving the
module and the intertwining maps unchanged. -/
theorem IsKPL2RightTranslationIsotypic.comp_group
    {M : Type} [AddCommGroup M] [Module ℂ M] {π : Representation ℂ G M}
    {j : G →* D.cocycle.Extension} (h : IsKPL2RightTranslationIsotypic ν hν π j X)
    (e : H →* G) (k : H →* D.cocycle.Extension) (he : ∀ a, j (e a) = k a) :
    IsKPL2RightTranslationIsotypic ν hν (π.comp e) k X := by
  obtain ⟨⟨T, ⟨hX, hT⟩, hn⟩, hs⟩ := h
  refine ⟨⟨T, ⟨hX, fun a x => ?_⟩, hn⟩, hs.trans (Submodule.topologicalClosure_mono ?_)⟩
  · rw [← he]
    exact hT _ _
  · refine iSup_le fun S => iSup_le fun hS => le_iSup_of_le S (le_iSup_of_le ⟨hS.1, ?_⟩ le_rfl)
    intro a x
    rw [← he]
    exact hS.2 _ _

variable [TopologicalSpace G] [TopologicalSpace H]

private theorem transportLine (e : H ≃ₜ* G) (j : G →* D.cocycle.Extension)
    (k : H →* D.cocycle.Extension) (hj : ∀ a, j a = k (e.symm a))
    (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (L : Subgroup H)
    (he : ∀ x, e.symm x ∈ L ↔ x ∈ U)
    {M : Type} [AddCommGroup M] [Module ℂ M] (π : Representation ℂ G M)
    (ha : IsAdmissible π) (hi : π.IsIrreducible) (his : IsKPL2RightTranslationIsotypic ν hν π j X)
    (hd : Module.finrank ℂ (fixedVectors π U.toSubgroup) = 1) :
    IsOpen (L : Set H) ∧ IsCompact (L : Set H) ∧
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (τ : Representation ℂ H V),
      IsAdmissible τ ∧ τ.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν τ k X ∧
        fixedVectors τ L ≠ ⊥ ∧ Module.finrank ℂ (fixedVectors τ L) ≤ 1 := by
  have hL : L.comap e.symm.toMonoidHom = U.toSubgroup := Subgroup.ext he
  have heq : (L : Set H) = e.symm '' (U : Set G) := by
    ext x
    obtain ⟨y, rfl⟩ := e.symm.surjective x
    exact (he y).trans ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, hz, hz'⟩ => e.symm.injective hz' ▸ hz⟩
  have hdim : Module.finrank ℂ (fixedVectors (π.comp e.toMonoidHom) L) = 1 := by
    rw [fixedVectors_comp_mulEquiv π e.toMulEquiv L]
    exact (congrArg (fun B => Module.finrank ℂ (fixedVectors π B)) hL).trans hd
  refine ⟨heq.symm ▸ ?_, heq.symm ▸ ?_, M, inferInstance, inferInstance, π.comp e.toMonoidHom,
    isAdmissible_comp_continuousMulEquiv π e ha,
    (isIrreducible_comp_continuousMulEquiv_iff π e).mpr hi,
    his.comp_group e.toMonoidHom k (fun a => (hj (e a)).trans (congrArg k (e.symm_apply_apply a))),
    ?_, hdim.le⟩
  · exact e.symm.isOpenMap _ U.isOpen
  · exact hU.image e.symm.continuous
  · intro hz
    rw [hz] at hdim
    simp at hdim

end Transport

namespace KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : HeightOneSpectrum (𝓞 K))

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (σ).Extension
local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "k" => C.datum.localEmbedding (.inl v)
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift

private theorem coordEmbedding {A B L P : Type} [Group A] [Group B] [Group L] [Group P]
    (e : A ≃* B) (f : L ≃* B) (ι : A →* P) (j₀ : B →* P) (he : ∀ y, j₀ y = ι (e.symm y))
    (x : L) : j₀ (f x) = ι ((f.trans e.symm) x) := he _

theorem traceLocalEquiv_embedding (x : G) : j x = k (C.traceLocalEquiv v x) :=
  coordEmbedding (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c C.hc C.ρ C.hJ C.s C.hs)
    (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ) k
    (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs)
    (kpFinitePlaceAdelicEmbedding_apply hζ c C.hc C.ρ C.hJ C.s C.hs v) x

/-- The change from a restricted product coordinate to the twisted local group. -/
def traceLocalHomeomorph (S : LocalSplitData (projection σ)) :
    letI := C.topology
    letI := S.topology
    (C.datum.localCocycle (.inl v)).Extension ≃ₜ* G := by
  let := C.topology
  let := S.topology
  let e := (C.traceLocalEquiv v).symm
  have he : IsHomeomorph e := C.isHomeomorph_twisted v S
  exact ⟨e, he.continuous, e.toEquiv.continuous_symm_iff.mpr he.isOpenMap⟩

/-- The level and local model data at an outside coordinate. -/
def OutsideLine (b : KTheory.NumberFieldPlace K) :
    letI := C.topology
    ∀ {ν : Measure Q} (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν),
      Submodule ℂ (Lp ℂ 2 ν) → Prop := by
  let := C.topology
  intro ν hν X
  let L := C.datum.liftedLevel b
  exact IsOpen (L : Set (C.datum.localCocycle b).Extension) ∧
    IsCompact (L : Set (C.datum.localCocycle b).Extension) ∧
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M)
      (τ : Representation ℂ (C.datum.localCocycle b).Extension M),
      IsAdmissible τ ∧ τ.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν τ (C.datum.localEmbedding b) X ∧
        fixedVectors τ L ≠ ⊥ ∧ Module.finrank ℂ (fixedVectors τ L) ≤ 1

theorem outsideLine_of_tame (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
      {X : Submodule ℂ (Lp ℂ 2 ν)}, C.HasTameLine v hv hν X → C.OutsideLine (.inl v) hν X := by
  let := C.topology
  let D := C.tameSplit v hv
  let := D.topology
  intro ν hν X h
  obtain ⟨M, _, _, π, ha, hi, his, hd⟩ := h
  exact transportLine (C.traceLocalHomeomorph v D) j k (C.traceLocalEquiv_embedding v)
    (kpLiftOpenSubgroup σ D) (isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv))
    (C.datum.liftedLevel (.inl v)) (C.traceLocalEquiv_level v hv) π ha hi his hd

open GeneralLinear.Iwasawa (IsUniformizingElement)

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)

private theorem outside_of_finite {V : Finset (Global.FinitePlace K)}
    (P : KTheory.NumberFieldPlace K → Prop) (h : ∀ w : {u // u ∉ V}, P (.inl w.val)) :
    ∀ b ∉ Set.range (selected V), b ∉ kpArchimedeanPlaces K → P b := by
  rintro (w | w) hw hinf
  · exact h ⟨w, fun hm => hw ⟨⟨w, hm⟩, rfl⟩⟩
  · exact (hinf (inr_mem_kpArchimedeanPlaces w)).elim

theorem outsideLine_cuspidal (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
    {V : Finset (Global.FinitePlace K)} (i : KPSphericalCuspidalFamily n r e V)
    (hv : ∀ w : {u // u ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (ϖ : ∀ w : {u // u ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ)
    (hϖ : ∀ w : {u // u ∉ V}, IsUniformizingElement
      (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w)) :
    letI := C.topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
      {X : Submodule ℂ (Lp ℂ 2 ν)},
    (∀ w ∉ V, IsKPFinitePlaceGlobalLift hζ w c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property
      e ν hν i.val.1 X) →
    ∀ b ∉ Set.range (selected V), b ∉ kpArchimedeanPlaces K → C.OutsideLine b hν X := by
  let := C.topology
  intro ν hν X hl
  refine outside_of_finite (V := V) (fun b => C.OutsideLine b hν X) ?_
  intro w
  exact C.outsideLine_of_tame w.val (hv w) hν (C.hasTameLine_cuspidal e hr h1 i w
    (hv w) (he w.val) (ϖ w) (hϖ w) hν X (hl w.val w.property))

end KPTraceCoverData
end Langlands.KazhdanPatterson
