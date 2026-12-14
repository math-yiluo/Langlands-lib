import Langlands.Covering.KazhdanPatterson.KPCuspidalSatakeParameters
import Langlands.Covering.KazhdanPatterson.KPIsobaricBlockProduct
import Langlands.BaseChange.SatakeCharacter

/-! # Reassembling the spherical expansion from its cuspidal fibres -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure Langlands.Global Langlands.Automorphic
open Langlands.BaseChange Langlands.Correspondence Langlands.Unramified Langlands.TraceFormula
open IsDedekindDomain Filter NumberField KTheory GlobalClassFieldTheory.Reciprocity

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {n r : ℕ} {e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
  {V : Finset (Global.FinitePlace K)}

namespace KPSphericalCuspidalFamily

local notation "I" => KPSphericalCuspidalFamily n r e V

/-- The singleton datum attached to a member of the family. -/
def datum (i : I) : IsobaricData K :=
  IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank i.val.1.isoClass)

/-- The whole family of good-place spectra determines the singleton, and the
singleton determines the spectra even at the individually specified places. -/
theorem datum_eq_iff (i j : I) : i.datum = j.datum ↔ i.parameters = j.parameters := by
  constructor
  · intro h
    have hc : i.val.1.isoClass = j.val.1.isoClass := by
      apply PositiveRankCuspidalClass.ofFixedRank_injective r
      simpa only [datum, IsobaricData.ofCuspidal, Multiset.singleton_inj] using h
    obtain ⟨P, hP⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff i.val.1
      i.val.2).mp i.property.2.1
    obtain ⟨Q, hQ⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff i.val.1
      j.val.2).mp (hc.symm ▸ j.property.2.1)
    funext w
    unfold parameters
    generalize_proofs hi hj
    revert hi hj
    rw [← hP, ← hQ]
    intro hi hj
    exact P.spectralSystem_eigenvalues_eq Q w.val hi hj
  · intro h
    apply i.isobaric.unique j.isobaric
    filter_upwards with v hv hw
    rw [h]

/-- Compatibility of a family of sets with the good-place spectra. Two fibres
with a common point must have equal spectra, and equal spectra give equal fibres. -/
def CompatibleFibres {X : Type} (L : I → X → Prop) : Prop :=
  (∀ i j x, L i x → L j x → i.parameters = j.parameters) ∧
  (∀ i j, i.parameters = j.parameters → L i = L j)

private theorem exists_index {X : Type} {L : I → X → Prop} (hL : CompatibleFibres L) :
    ∃ δ : X → IsobaricData K, ∀ i x, δ x = i.datum ↔ L i x := by
  classical
  suffices ∀ x, ∃ D : IsobaricData K, ∀ i, D = i.datum ↔ L i x by
    choose δ hδ using this
    exact ⟨δ, fun i x => hδ x i⟩
  intro x
  by_cases hx : ∃ i, L i x
  · obtain ⟨i, hi⟩ := hx
    refine ⟨i.datum, fun j => ⟨fun h => ?_, fun hj => (datum_eq_iff i j).mpr (hL.1 i j x hi hj)⟩⟩
    rw [← hL.2 i j ((datum_eq_iff i j).mp h)]
    exact hi
  · refine ⟨0, fun i => iff_of_false ?_ (fun h => hx ⟨i, h⟩)⟩
    simp [datum, IsobaricData.ofCuspidal]

private theorem exists_parameters :
    ∃ u : IsobaricData K → {v // v ∉ V} → Eigenvalues (r + 1),
      (∀ i : I, u i.datum = i.parameters) ∧
      ∀ D, (∃ i : I, u D = i.parameters) ∨ u D = fun _ => Eigenvalues.ofTuple (fun _ => 1) := by
  classical
  let p₀ : {v // v ∉ V} → Eigenvalues (r + 1) := fun _ => Eigenvalues.ofTuple (fun _ => 1)
  let u := Function.extend (datum : I → IsobaricData K) parameters (fun _ => p₀)
  refine ⟨u, ?_, ?_⟩
  · intro i
    have h : ∃ j : I, j.datum = i.datum := ⟨i, rfl⟩
    exact (dite_eq_left h).trans ((datum_eq_iff h.choose i).mp h.choose_spec)
  · intro D
    by_cases h : ∃ i : I, i.datum = D
    · exact .inl ⟨h.choose, dite_eq_left h⟩
    · exact .inr (dite_eq_right h)

local instance (p : ℕ) [Fact p.Prime] (F : PadicField.{0} p) (r : ℕ) :
    IsInvInvariant (sphericalHaar F r) := sphericalHaar_isInvInvariant F r

local instance (p : ℕ) [Fact p.Prime] (F : PadicField.{0} p) (r : ℕ) :
    IsMulRightInvariant (sphericalHaar F r) := by
  rw [sphericalHaar_eq_generalLinearHaar F r]
  exact RankinSelberg.generalLinearHaarRightInvariant F.Carrier r

local notation "W" => {v // v ∉ V}

set_option maxHeartbeats 2600000 in
private theorem exists_characters {q : W → ℕ} [∀ w, Fact (q w).Prime]
    (E : ∀ w, PadicField.{0} (q w)) (hp : ∀ (i : I) (w : W), KPUnitarySatakeParameter (E w) (i.parameters w))
    (u : IsobaricData K → W → Eigenvalues (r + 1))
    (hu : ∀ D, (∃ i : I, u D = i.parameters) ∨ u D = fun _ => Eigenvalues.ofTuple (fun _ => 1)) :
    ∃ χ : IsobaricData K → ∀ w : W, SphericalHeckeAlgebra (E w) r →ₐ[ℂ] ℂ,
      (∀ D (w : W), IsSatakeCharacter (E w) r (u D w) (χ D w)) ∧
      (∀ w h, ∃ B : ℝ, ∀ D, ‖χ D w h‖ ≤ B) ∧
      ∀ w h, ∃ h', ∀ D, χ D w h' = starRingEnd ℂ (χ D w h) := by
  let p₀ : Eigenvalues (r + 1) := Eigenvalues.ofTuple (fun _ => 1)
  have he : conjSpectrum (p₀.map Inv.inv) = p₀ := by
    apply Sym.ext
    simp [p₀, Eigenvalues.ofTuple, conjSpectrum]
  choose χ hχ using fun D (w : W) => (satakeCharacter _ (E w) r).1 (u D w)
  refine ⟨χ, hχ, ?_, ?_⟩
  · intro w h
    obtain ⟨ψ, hψ⟩ := (satakeCharacter _ (E w) r).1 p₀
    refine ⟨max (∫ g, ‖h g‖ ∂sphericalHaar (E w) r) ‖ψ h‖, fun D => ?_⟩
    have hc := hχ D w
    rcases hu D with ⟨i, hi⟩ | h₀
    · rw [hi] at hc
      exact le_max_of_le_left (((hp i w).bound_star hc h).1)
    · rw [h₀] at hc
      rw [hc.unique hψ]
      exact le_max_right _ _
  · intro w h
    refine ⟨star h, fun D => ?_⟩
    have hc := hχ D w
    rcases hu D with ⟨i, hi⟩ | h₀
    · rw [hi] at hc
      exact ((hp i w).bound_star hc h).2
    · rw [h₀] at hc
      exact (isSatakeCharacter_adjoint_iff hc).mpr he h

private theorem regroup {X Y : Type} (δ : X → Y) {b : X → ℂ} (hb : Summable b)
    {Z : Type} (χ : Y → Z → ℂ) (hχ : ∀ w, ∃ B : ℝ, ∀ y, ‖χ y w‖ ≤ B) (T : Finset Z) :
    ∃ z : ℂ, HasSum (fun x => b x * ∏ w ∈ T, χ (δ x) w) z ∧
      HasSum (fun y => (∑' x : δ ⁻¹' {y}, b x) * ∏ w ∈ T, χ y w) z := by
  choose B hB using hχ
  have hs : Summable (fun x => b x * ∏ w ∈ T, χ (δ x) w) := by
    apply (hb.norm.mul_right (∏ w ∈ T, B w)).of_norm_bounded
    intro x
    rw [norm_mul, norm_prod]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun w _ => hB w _)) (norm_nonneg _)
  refine ⟨_, hs.hasSum, (hs.hasSum.tsum_fiberwise δ).congr_fun ?_⟩
  intro y
  rw [← tsum_mul_right]
  apply tsum_congr
  intro x
  rw [show δ x.val = y from x.property]

set_option maxHeartbeats 4500000 in
/-- A summable family concentrated on compatible cuspidal fibres gives two
spherical expansions. The coefficient at each singleton is the sum over its fibre. -/
theorem exists_satakeExpansion_of_unitary {q : W → ℕ} [∀ w, Fact (q w).Prime]
    (E : ∀ w, PadicField.{0} (q w)) (hp : ∀ (i : I) (w : W), KPUnitarySatakeParameter (E w) (i.parameters w))
    {X : Type} {L : I → X → Prop} (hL : CompatibleFibres L)
    {b : X → ℂ} (hb : Summable b) (hs : ∀ x, b x ≠ 0 → ∃ i, L i x) :
    ∃ l : IsobaricData K → ℂ,
      KPSatakeExpansion V r E b l
        (fun i : I => PositiveRankCuspidalClass.ofFixedRank i.val.1.isoClass) parameters L ∧
      (∀ i, HasSum (fun x : {x // L i x} => b x.val) (l i.datum)) ∧
      ∀ D, l D ≠ 0 → ∃ i : I, D = i.datum := by
  obtain ⟨δ, hδ⟩ := exists_index hL
  obtain ⟨u, hu, hu'⟩ := exists_parameters (V := V) (n := n) (r := r) (e := e)
  obtain ⟨χ, hχ, hB, hstar⟩ := exists_characters E hp u hu'
  let l (D : IsobaricData K) := ∑' x : δ ⁻¹' {D}, b x
  have hl (D) (h : l D ≠ 0) : ∃ i : I, D = i.datum := by
    by_contra hn
    apply h
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    intro x
    by_contra hx
    obtain ⟨i, hi⟩ := hs x.val hx
    exact hn ⟨i, (show δ x.val = D from x.property).symm.trans ((hδ i x.val).mpr hi)⟩
  refine ⟨l, ?_, ?_, hl⟩
  · let a : (X ⊕ Empty) ⊕ IsobaricData K → IsobaricData K := Sum.elim (Sum.elim δ Empty.elim) id
    refine ⟨Empty, Empty.elim, u ∘ a, χ ∘ a, fun k => hχ (a k), hu, ?_, ?_,
      fun j => j.elim, ?_, ?_, ?_, ?_⟩
    · intro i x hx
      exact (congrArg u ((hδ i x).mpr hx)).trans (hu i)
    · intro i x hx he
      obtain ⟨j, hj⟩ := hs x hx
      have hp := ((congrArg u ((hδ j x).mpr hj)).trans (hu j)).symm.trans he
      exact (hδ i x).mp (((hδ j x).mpr hj).trans ((datum_eq_iff j i).mpr hp))
    · intro D hD
      obtain ⟨i, rfl⟩ := hl D hD
      change KPHasIsobaricParameters (V := V) i.datum (u i.datum)
      rw [hu]
      exact i.isobaric
    · intro w h
      obtain ⟨B, h⟩ := hB w h
      exact ⟨B, fun k => h (a k)⟩
    · intro w h
      obtain ⟨g, hg⟩ := hstar w h
      exact ⟨g, fun k => hg (a k)⟩
    · intro T h
      obtain ⟨z, hcov, hlin⟩ := regroup δ hb (fun D w => χ D w (h w)) (fun w => hB w (h w)) T
      refine ⟨z, ?_, hlin⟩
      exact (Equiv.sumEmpty X Empty).symm.hasSum_iff.mp hcov
  · intro i
    let E : {x // L i x} ≃ (δ ⁻¹' {i.datum} : Set X) :=
      Equiv.subtypeEquivRight fun x => (hδ i x).symm
    exact (E.hasSum_iff (f := fun x => b x.val)).mpr (hb.subtype _).hasSum

/-- Specialization to the spherical Hecke algebras at the given finite places. -/
theorem exists_satakeExpansion {X : Type} {L : I → X → Prop} (hL : CompatibleFibres L)
    {b : X → ℂ} (hb : Summable b) (hs : ∀ x, b x ≠ 0 → ∃ i, L i x) :
    ∃ l : IsobaricData K → ℂ,
      KPFiniteSatakeExpansion V r b l
        (fun i : I => PositiveRankCuspidalClass.ofFixedRank i.val.1.isoClass) parameters L ∧
      (∀ i, HasSum (fun x : {x // L i x} => b x.val) (l i.datum)) ∧
      ∀ D, l D ≠ 0 → ∃ i : I, D = i.datum :=
  exists_satakeExpansion_of_unitary (q := fun w => CompletionPadic.residuePrime w.val)
    (fun w => CompletionPadic.padicField w.val) unitary hL hb hs

end KPSphericalCuspidalFamily

end Langlands.KazhdanPatterson
