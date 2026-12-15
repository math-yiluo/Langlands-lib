import Langlands.Covering.KazhdanPatterson.KPFixedCentreSectorMoment
import Langlands.Covering.KazhdanPatterson.KPTraceOutsideLine
import Langlands.Covering.KazhdanPatterson.KPIsotypicCharacter

/-! # Tame local models for every summand in a central expansion -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.Hecke.HeckeAlgebra

section General
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  {σ : RationalGL K r →* D.cocycle.Extension}
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}

variable {i : KTheory.NumberFieldPlace K} {X : Submodule ℂ (Lp ℂ 2 ν)}
local notation "L" => (D.localCocycle i).Extension

/-- A compact open lifted level and an irreducible local model with at most
one fixed line. This includes the case with no fixed vector. -/
def HasKPTameModel (hν : IsKPQuotientRightInvariant D σ ν) (X : Submodule ℂ (Lp ℂ 2 ν))
    (i : KTheory.NumberFieldPlace K) : Prop :=
  IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension) ∧
  IsCompact (D.liftedLevel i : Set (D.localCocycle i).Extension) ∧
  ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
    (ρ : Representation ℂ (D.localCocycle i).Extension U),
    IsAdmissible ρ ∧ ρ.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν ρ (D.localEmbedding i) X ∧
    Module.finrank ℂ (fixedVectors ρ (D.liftedLevel i)) ≤ 1

theorem HasKPTameModel.of_equiv {G : Type} [Group G] [TopologicalSpace G]
    (e : L ≃ₜ* G) (j : G →* D.cocycle.Extension) (he : ∀ g, j g = D.localEmbedding i (e.symm g))
    (J : OpenSubgroup G) (hJ : IsCompact (J : Set G)) (hj : ∀ g, e.symm g ∈ D.liftedLevel i ↔ g ∈ J)
    {U : Type} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ G U}
    (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible) (his : IsKPL2RightTranslationIsotypic ν hν ρ j X)
    (hd : fixedVectors ρ J.toSubgroup ≠ ⊥ → Module.finrank ℂ (fixedVectors ρ J.toSubgroup) = 1) :
    HasKPTameModel hν X i := by
  have hJ' : (D.liftedLevel i).comap e.symm.toMonoidHom = J.toSubgroup := Subgroup.ext hj
  have hlev : (D.liftedLevel i : Set L) = e.symm '' (J : Set G) := by
    ext x
    obtain ⟨y,rfl⟩ := e.symm.surjective x
    exact (hj y).trans ⟨fun h => ⟨y,h,rfl⟩, fun ⟨z,hz,h⟩ => e.symm.injective h ▸ hz⟩
  refine ⟨hlev.symm ▸ e.symm.isOpenMap _ J.isOpen, hlev.symm ▸ hJ.image e.symm.continuous,
    U, inferInstance, inferInstance, ρ.comp e.toMonoidHom,
    isAdmissible_comp_continuousMulEquiv ρ e ha, (isIrreducible_comp_continuousMulEquiv_iff ρ e).mpr hi,
    his.comp_group e.toMonoidHom _ (fun x => (he (e x)).trans
      (congrArg (D.localEmbedding i) (e.symm_apply_apply x))), ?_⟩
  rw [fixedVectors_comp_mulEquiv ρ e.toMulEquiv (D.liftedLevel i)]
  change Module.finrank ℂ (fixedVectors ρ ((D.liftedLevel i).comap e.symm.toMonoidHom)) ≤ 1
  rw [hJ']
  by_cases h : fixedVectors ρ J.toSubgroup = ⊥
  · rw [h]
    simp
  exact (hd h).le

variable [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]

/-- Spherical convolution at the lifted level realizes a replacement with
multiplier given by the canonical isotypic character. -/
theorem HasKPTameModel.replacement (h : HasKPTameModel hν X i)
    [T2Space L] [LocallyCompactSpace L] [SecondCountableTopology L] [TotallyDisconnectedSpace L]
    [MeasurableSpace L] [BorelSpace L] (μ : Measure L) [μ.IsHaarMeasure]
    (a : Corner μ ⟨D.liftedLevel i,h.1⟩ h.2.1) (b : L → ℂ)
    (hb : ∀ k ∈ D.liftedLevel i, ∀ x, b (k * x) = b x) :
    IsKPSphericalReplacement hν X i b (kpCornerConvolution μ ⟨D.liftedLevel i,h.1⟩ h.2.1 a b)
      (kpIsotypicCharacter μ hν (D.localEmbedding i) X
        (Character.cornerTestFunction μ ⟨D.liftedLevel i,h.1⟩ h.2.1 a)) := by
  obtain ⟨U,g,m,ρ,ha,hi,his,hd⟩ := h.2.2
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    μ,inferInstance,⟨D.liftedLevel i,h.1⟩,h.2.1,a,U,g,m,ρ,ha,his,hd,fun k => hb _ k.property,rfl,?_⟩
  rw [kpIsotypicCharacter_eq μ ha his hi]

end General

namespace KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : HeightOneSpectrum (𝓞 K))

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (σ).Extension
local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift

/-- The tame model exists on every genuine discrete summand, without
restricting the summands to the support of any particular test. -/
theorem tameModel (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {X : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
      HasKPTameModel hν X (.inl v) := by
  let := C.topology
  let D := C.tameSplit v hv
  let := D.topology
  intro ν hν hfin X hx
  obtain ⟨U,_,_,ρ,ha,hi,his,hd⟩ := C.exists_tameTraceModel v hv ν hν hfin X hx
  exact HasKPTameModel.of_equiv (C.traceLocalHomeomorph v D) j (C.traceLocalEquiv_embedding v)
    (kpLiftOpenSubgroup σ D) (isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv))
    (C.traceLocalEquiv_level v hv) ha hi his hd

end KPTraceCoverData
end Langlands.KazhdanPatterson
