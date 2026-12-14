import Langlands.Covering.KazhdanPatterson.KPTameDiscreteSpectrum

/-! # Sphericity of every lift of a spherical cuspidal component -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r + 1) c)

section Local

variable (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "D" => C.tameSplit v hv
local notation "U" => kpLiftOpenSubgroup σ (C.tameSplit v hv)
local notation "hU" => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
local notation "E" => CompletionPadic.padicField v
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property

local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift

/-- The subspace admits an irreducible admissible isotypic model with
one-dimensional fixed vectors for the normalized tame splitting. -/
def HasTameLine :
    letI := C.topology
    ∀ {ν : Measure Q} (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν),
      Submodule ℂ (Lp ℂ 2 ν) → Prop := by
  let := C.topology
  let := (D).topology
  intro ν hν X
  exact ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (π : Representation ℂ G M),
    IsAdmissible π ∧ π.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν π j X ∧
      Module.finrank ℂ (fixedVectors π (D).lift.range) = 1

/-- The last standard scalar of the prescribed parameter is nonzero.
Any character lift has that same value on the corresponding corner test,
so its integral fixed space cannot vanish. -/
theorem hasTameLine_of_lift (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c) :
    letI := C.topology
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (ϖ : Fvˣ) (S : CuspidalOperatorRealization K r)
      (u : Eigenvalues (r+1)), C.HasTameLiftParameter v hv e μ ϖ S u →
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
      (X : Submodule ℂ (Lp ℂ 2 ν)),
    IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e ν hν S X →
    C.HasTameLine v hv hν X := by
  let := C.topology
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
  intro μ hμ ϖ S u hu ν hν X
  rintro ⟨Wt, W, _, _, _, _, τt, τ, his, hlin, Dv, hDv, hL⟩
  have hl := hL.change_split (D' := D) (kpLocalTopology_eq hDv (C.isHomeomorph_twisted v D))
  have ha := hl.2.2.2.choose
  have hn := standardHeckeScalar_last_ne_zero E u
  rw [(C.hasTameLiftParameter_iff_scalars v hv e hr h1 μ ϖ S u).mp hu] at hn
  unfold tameLiftScalars at hn
  rw [kpLinearLiftCharacter_eq C.hcoeff kpGoodRegularSupport hr h1 D μ ha hlin hl] at hn
  have hne : fixedVectors τt (D).lift.range ≠ ⊥ := by
    intro hz
    apply hn
    exact Character.distribution_cornerTestFunction_of_finrank_eq_zero μ τt ha U hU
      (show Module.finrank ℂ (fixedVectors τt (D).lift.range) = 0 by rw [hz]; simp) _
  have hdiag (a b : Fin (r+1) → Fvˣ) :
      σ (diagonalUnits a, diagonalUnits b) = torusPairing Hv c a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b
  exact ⟨Wt, inferInstance, inferInstance, τt, ha, hl.1, his,
    kpTameSphericalFixedLine (C.tameSplit_normalized v hv)
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
      (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
      Hv c (Or.inr rfl) hdiag εv τt ha hl.1 hl.2.1 hne⟩

end Local

open GeneralLinear.Iwasawa (IsUniformizingElement)

variable (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)

theorem hasTameLine_cuspidal (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
    {V : Finset (Global.FinitePlace K)} (i : KPSphericalCuspidalFamily n r e V)
    (w : {u // u ∉ V})
    (hw : (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (he : Continuous (e w.val) ∧ Continuous (e w.val).symm)
    (ϖ : (HeightOneSpectrum.adicAbv K w.val).Completionˣ)
    (hϖ : IsUniformizingElement (ValuativeRel.valuation _) ϖ) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) (X : Submodule ℂ (Lp ℂ 2 ν)),
    IsKPFinitePlaceGlobalLift hζ w.val c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e ν hν i.val.1 X →
    C.HasTameLine w.val hw hν X := by
  let := C.topology
  let D := C.tameSplit w.val hw
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  let G := (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  have h := C.hasTameLiftParameter_cuspidal e (h1 (r+1) (Nat.succ_lt_succ hr) le_rfl).2
    i w hw he Measure.haar ϖ hϖ
  intro ν hν
  exact C.hasTameLine_of_lift w.val hw e hr h1 Measure.haar ϖ _ _ h hν

end Langlands.KazhdanPatterson.KPTraceCoverData
