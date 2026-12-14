import Langlands.Covering.KazhdanPatterson.KPStandardCosetDetermination
import Langlands.Covering.KazhdanPatterson.KPTameWordTrace
import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftTransport

/-! # Tame lift parameters and isotypic components -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)
open NormalizedTwoCocycle.Extension (inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

section Local

variable (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "D" => C.tameSplit v hv
local notation "U" => kpLiftOpenSubgroup σ (C.tameSplit v hv)
local notation "hU" => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
local notation "E" => CompletionPadic.padicField v
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property

/-- The parameter of a smooth spherical model in the coordinates used by
the global spectral system. -/
def tameModelParameter :
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (_ϖ : Fvˣ) {V : Type} [AddCommGroup V] [Module ℂ V]
      (τ : Representation ℂ G V) (_ : IsAdmissible τ)
      (_ : Module.finrank ℂ (fixedVectors τ (D).lift.range) = 1), Eigenvalues (r + 1) := by
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro μ hμ ϖ V _ _ τ ha hd
  exact kpCoverStandardParameter σ μ U hU ϖ τ ha hd E

private theorem diag (a b : Fin (r + 1) → Fvˣ) :
    σ (diagonalUnits a, diagonalUnits b) = torusPairing Hv c a b := by
  rw [kpFinitePlaceTwistedCocycle_apply]
  exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b

variable (hgcd : Int.gcd (n : ℤ) (((r + 1 : ℕ) : ℤ) * (1 + 2 * c) - 1) = 1)

include hgcd in
/-- For a genuine discrete subspace containing a nonzero integral fixed vector,
the parameter detects the isotypic relation with any genuine spherical model. -/
theorem tameParameter_eq_iff :
    letI := C.topology
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (μ : Measure G) [μ.IsHaarMeasure] (ϖ : Fvˣ),
    IsUniformizingElement (ValuativeRel.valuation Fv) ϖ → HasKPStandardGenerators Fv r ϖ →
    ∀ (X : Submodule ℂ (Lp ℂ 2 ν)), IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    (∃ x ∈ X, x ≠ 0 ∧ ∀ g ∈ (D).lift.range, kpL2RightAction ν hν (j g) x = x) →
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ G V)
      (ha : IsAdmissible τ) (hd : Module.finrank ℂ (fixedVectors τ (D).lift.range) = 1),
    τ.IsIrreducible → (∀ a x, τ (inl σ a) x = ((εv).val a : ℂ) • x) →
    (C.tameParameter v hv hν μ ϖ X = C.tameModelParameter v hv μ ϖ τ ha hd ↔
      IsKPL2RightTranslationIsotypic ν hν τ j X) := by
  let := C.topology
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro ν hν hfin μ hμ ϖ hϖ hgen X hX hx V _ _ τ ha hd hi ht
  have hc := C.continuous_twisted_orbit v D ν hν hfin
  have eqn {W : Type} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W)
      (hb : IsAdmissible π) (db : Module.finrank ℂ (fixedVectors π (D).lift.range) = 1)
      (his : IsKPL2RightTranslationIsotypic ν hν π j X) :
      C.tameParameter v hv hν μ ϖ X = C.tameModelParameter v hv μ ϖ π hb db :=
    kpLocalSphericalParameter_eq hν μ j hc U hU E (kpCoverStandardTest σ μ U hU ϖ) X π hb db
      (kpCoverStandardTest_zero σ μ U hU ϖ) (kpCoverStandardTest_last_isUnit σ μ U hU ϖ) his hx
  refine ⟨fun he => ?_, eqn τ ha hd⟩
  obtain ⟨W, _, _, π, hb, hj, his, hline⟩ := C.exists_tameTraceModel v hv ν hν hfin X hX
  have db := hline (IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν μ j hc U hU X π his hx hb.1)
  have hπ := (kpTraceIsotypic C v hX π his hj).2
  obtain ⟨e⟩ := equiv_of_kpCoverStandardParameter hϖ (C.tameSplit_normalized v hv)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
    Hv c (Or.inr rfl) (C.diag v) εv hgcd π τ hgen μ hb ha hj hi hπ ht db hd E
    ((eqn π hb db his).symm.trans he)
  exact his.of_precomp_equiv e.symm

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)

/-- A spherical model with parameter `u` admits the character lift to the
finite component of `S`, expressed through the specified field comparison. -/
def HasTameLiftParameter :
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ (μ : Measure G) [μ.IsHaarMeasure], Fvˣ → CuspidalOperatorRealization K r →
      Eigenvalues (r + 1) → Prop := by
  let := (D).topology
  let : MeasurableSpace G := borel _
  intro μ hμ ϖ S u
  exact ∃ (Wt W : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τt : Representation ℂ G Wt) (τ : Representation ℂ (GeneralLinear (r + 1) Fv) W)
      (ha : IsAdmissible τt) (hd : Module.finrank ℂ (fixedVectors τt (D).lift.range) = 1),
      u = C.tameModelParameter v hv μ ϖ τt ha hd ∧
      IsCuspidalRealizationLocalComponent S v
        (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map (e v).toRingHom)) ∧
      IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v)
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ) Hv c D εv τt τ

include hgcd in
/-- On the spherical discrete spectrum the finite-place lift predicate factors
through the tame parameter. -/
theorem globalLift_iff_hasTameLiftParameter :
    letI := C.topology
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (μ : Measure G) [μ.IsHaarMeasure] (ϖ : Fvˣ),
    IsUniformizingElement (ValuativeRel.valuation Fv) ϖ → HasKPStandardGenerators Fv r ϖ →
    ∀ (X : Submodule ℂ (Lp ℂ 2 ν)), IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    (∃ x ∈ X, x ≠ 0 ∧ ∀ g ∈ (D).lift.range, kpL2RightAction ν hν (j g) x = x) →
    ∀ S : CuspidalOperatorRealization K r,
    IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e ν hν S X ↔
      C.HasTameLiftParameter v hv e μ ϖ S (C.tameParameter v hv hν μ ϖ X) := by
  let := C.topology
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := (D).t2Space
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro ν hν hfin μ hμ ϖ hϖ hgen X hX hx S
  constructor
  · rintro ⟨Wt, W, _, _, _, _, τt, τ, his, hlin, Dv, hDv, hL⟩
    have hl := hL.change_split (D' := D) (kpLocalTopology_eq hDv (C.isHomeomorph_twisted v D))
    have ha := hl.2.2.2.choose
    have hc := C.continuous_twisted_orbit v D ν hν hfin
    have hne := IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν μ j hc U hU X τt his hx ha.1
    have hd := kpTameSphericalFixedLine (C.tameSplit_normalized v hv)
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
      (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
      Hv c (Or.inr rfl) (C.diag v) εv τt ha hl.1 hl.2.1 hne
    exact ⟨Wt, W, inferInstance, inferInstance, inferInstance, inferInstance, τt, τ, ha, hd,
      (C.tameParameter_eq_iff v hv hgcd hν μ ϖ hϖ hgen X hX hx τt ha hd hl.1 hl.2.1).mpr his,
      hlin, hl⟩
  · rintro ⟨Wt, W, _, _, _, _, τt, τ, ha, hd, he, hlin, hl⟩
    exact ⟨Wt, W, inferInstance, inferInstance, inferInstance, inferInstance, τt, τ,
      (C.tameParameter_eq_iff v hv hgcd hν μ ϖ hϖ hgen X hX hx τt ha hd hl.1 hl.2.1).mp he,
      hlin, D, C.isHomeomorph_twisted v D, hl⟩

end Local

open Langlands.Analysis

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
  (V : Finset (Global.FinitePlace K))

local notation "W" => {v // v ∉ V}
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "F₀" => fun w : W => (HeightOneSpectrum.adicAbv K w.val).Completion

/-- On the nonzero support of a genuine level-fixed compression trace the
simultaneous lift relation is exactly the family of local parameter conditions. -/
theorem tameTraceWeight_lift_iff
    (hgcd : Int.gcd (n : ℤ) (((r + 1 : ℕ) : ℤ) * (1 + 2 * c) - 1) = 1)
    (hv : ∀ w : W, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    let _top := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
    let G := fun w : W => ((σ₀) w).Extension
    let D := fun w : W => C.tameSplit w.val (hv w)
    let _t : ∀ w, TopologicalSpace (G w) := fun w => (D w).topology
    let _ms : ∀ w, MeasurableSpace (G w) := fun _ => borel _
    ∀ (μ : ∀ w, Measure (G w)) [∀ w, (μ w).IsHaarMeasure]
      (ϖ : ∀ w : W, ((F₀) w)ˣ),
    (∀ w, IsUniformizingElement (ValuativeRel.valuation ((F₀) w)) (ϖ w)) →
    (∀ w, HasKPStandardGenerators ((F₀) w) r (ϖ w)) →
    let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs
    let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (D w)
    let π := kpL2RightAction ν hν
    ∀ {B : Set (Submodule ℂ (Lp ℂ 2 ν))},
    (∀ X ∈ B, IsIrreducibleSubrepresentation π X) →
    ∀ {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}, (∀ x, T x ∈ kpGenuineL2 ν hν C.ε.val) →
    (∀ w g, g ∈ U w → ∀ x, π (j w g) (T x) = T x) →
    ∀ X, kpDiscreteTraceWeight B T X ≠ 0 → ∀ S : CuspidalOperatorRealization K r,
    (X ∈ B ∧ IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X ∧
      ∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e ν hν S X) ↔
    ∀ w : W, C.HasTameLiftParameter w.val (hv w) e (μ w) (ϖ w) S
      (C.tameParameter w.val (hv w) hν (μ w) (ϖ w) X) := by
  intro top ν hν hfin G D t ms μ hμ ϖ hϖ hgen j U π B hB T hg hfix X hn S
  obtain ⟨hx, hX⟩ := kpDiscreteTraceWeight_support hB hg hn
  obtain ⟨x, hmem, hne, hfixed⟩ := kpDiscreteTraceWeight_fixed (G := G) hν j U hB hg hfix hn
  have hw (w : W) := C.globalLift_iff_hasTameLiftParameter w.val (hv w) hgcd e hν
    (μ w) (ϖ w) (hϖ w) (hgen w) X hX ⟨x, hmem, hne, hfixed w⟩ S
  exact ⟨fun h w => (hw w).mp (h.2.2 w.val w.property),
    fun hall => ⟨hx, hX, fun v h => (hw ⟨v, h⟩).mpr (hall ⟨v, h⟩)⟩⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
