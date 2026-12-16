import Langlands.Covering.KazhdanPatterson.KPSectionPlaceEquiv
import Langlands.Covering.KazhdanPatterson.AdelicSemilocalVanishing
import Langlands.TraceFormula.GeneralLinearBaseChangeCentralizerEquiv
import Langlands.BaseChange.RegularOrbitParameters

/-! # Recovering local star matching from rational elements -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.Topology Filter IsDedekindDomain NumberField KTheory
open GlobalClassFieldTheory.Reciprocity BaseChange JacquetLanglands HarmonicAnalysis
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} {v : HeightOneSpectrum (𝓞 K)}
local notation "E" => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)
local notation "R" => GeneralLinear r K
local notation "B" => baseChange K E r

/-- A condition on rational elements holds locally in a finite product of completions,
with specified component `x` at the distinguished finite place. -/
def HasKPSectionRationalWindow (x : GeneralLinear r E) (p : R → Prop) : Prop :=
  ∃ (S : Finset (NumberFieldPlace K)) (hv : Sum.inl v ∈ S)
    (z : ∀ w : S, GeneralLinear r (placeCompletion K w.val)),
    z ⟨Sum.inl v, hv⟩ = x ∧
    ∀ᶠ t in 𝓝 z, ∀ g : R, (fun w : S => baseChange K (placeCompletion K w.val) r g) = t → p g

/-- The regularity condition can be imposed on the rational power itself. -/
theorem HasKPSectionRationalWindow.frequently {x : GeneralLinear r E} {p : R → Prop}
    (h : HasKPSectionRationalWindow x p) (hx : IsRegularSemisimple (x ^ n)) :
    ∃ᶠ y in 𝓝 x, ∃ g : R, p g ∧ IsRegularSemisimple (g ^ n) ∧ (B) g = y := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨S, hv, z, hz, hp⟩ := h
  let j : S := ⟨Sum.inl v, hv⟩
  have ht : Tendsto (fun t : ∀ w : S, GeneralLinear r (placeCompletion K w.val) =>
      (t j : GeneralLinear r E)) (𝓝 z) (𝓝 x) := hz ▸ (continuous_apply j).tendsto z
  have ho : ∀ᶠ y in 𝓝 x, IsRegularSemisimple (y ^ n) :=
    ((isOpen_regularSemisimple r).preimage (continuous_pow n)).mem_nhds hx
  intro hno
  obtain ⟨t, ⟨g, rfl⟩, hpt, hg, hf⟩ := ((mem_closure_iff_frequently.mp
    (kpNumberField_denseRange_generalLinear_map_pi r S z)).and_eventually
      (hp.and (ht.eventually (ho.and hno)))).exists
  apply hf
  refine ⟨g, hpt g rfl, TraceFormula.isRegularSemisimple_of_baseChange (L := E) ?_, rfl⟩
  rw [map_pow]
  exact hg

namespace KPSectionPlaceEquiv

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [NeZero n]
  {hζK : (primitiveRoots n K).Nonempty} {e : F ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
  {κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {C : KPTraceCoverData hζK r c}
  (P : KPSectionPlaceEquiv e κ H c ε C) (he : Continuous e) (he' : Continuous e.symm)
  (hn : (n : F) ≠ 0)
local notation "G" => GeneralLinear r F
local notation "τ" => κ.pointwiseMul (determinantTwist H c)
local notation "A" => BaseChange.generalLinearRingEquiv (n := r) e he he'
local notation "κv" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζK v 0 C.hc C.ρ
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζK v
local notation "τv" => kpFinitePlaceTwistedCocycle hζK v c C.hc C.ρ
local notation "Sv" => kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v) (κv) (Hv) c

private theorem test_star (ft : (τ).Extension → ℂ) (g : G) :
    (ft ∘ P.Φ.symm) ((Sv) ((A) g)) = ft (kpTwistedStarMap hn κ H c g) := by
  change ft (P.Φ.symm ((Sv) (generalLinearRingEquiv e g))) = _
  rw [← P.map_star hn, P.Φ.symm_apply_apply]

/-- Transport an interpolating pair to the designated completion. -/
theorem transport {f : G → ℂ} {ft : (τ).Extension → ℂ} (h : KPStarOrbitalMatch hn κ H c f ft) :
    KPStarOrbitalMatch (kpFinitePlace_natCast_ne_zero v) (κv) (Hv) c
      (f ∘ (A).symm) (ft ∘ P.Φ.symm) := by
  exact kpStarOrbitalMatch_transport hn _ κ (κv) H (Hv) c e he he'
    (fun g => congrArg f ((A).symm_apply_apply g)) (P.test_star he he' hn ft) h

/-- A local identity follows from matching the transported tests with one nonzero
measure per rational element satisfying the prescribed local conditions. -/
theorem identity_of_rational (D : LocalSplitData (projection (τ))) (f : SchwartzBruhat G)
    (ft : @SchwartzBruhat (τ).Extension D.topology) {x : G} (hx : IsRegularSemisimple (x ^ n))
    {p : R → Prop} (hw : HasKPSectionRationalWindow ((A) x) p)
    (hm : ∀ g : R, p g → IsRegularSemisimple (g ^ n) →
      HasKPSectionMatchedMeasure (τv) (f ∘ (A).symm) (ft ∘ P.Φ.symm) ((B) g) ((Sv) ((B) g))) :
    KPHeckeIntegralIdentity (τ) f ft x (kpTwistedStarMap hn κ H c x) := by
  apply kpHeckeIntegralIdentity_of_frequently hn κ H c D f ft hx
  have hx' : IsRegularSemisimple (((A) x) ^ n) := by
    rw [← map_pow, generalLinearRingEquiv_isRegularSemisimple_iff]
    exact hx
  intro hno
  have ht : Tendsto (A).symm (𝓝 ((A) x)) (𝓝 x) := by
    have ht' : Tendsto (A).symm (𝓝 ((A) x)) (𝓝 ((A).symm ((A) x))) :=
      (A).symm.continuous.tendsto ((A) x)
    rwa [ContinuousMulEquiv.symm_apply_apply] at ht'
  obtain ⟨y, ⟨g, hp, hg, hgy⟩, hf⟩ := ((hw.frequently hx').and_eventually (ht.eventually hno)).exists
  apply hf
  refine hasKPSectionMatchedMeasure_pullback hn _ κ (κv) H (Hv) c e he he'
    (f' := f ∘ (A).symm) (fun g => congrArg f ((A).symm_apply_apply g))
    (P.test_star he he' hn ft) ((A).symm y) ?_
  rw [ContinuousMulEquiv.apply_symm_apply, ← hgy]
  exact hm g hp hg

end KPSectionPlaceEquiv
end Langlands.KazhdanPatterson
