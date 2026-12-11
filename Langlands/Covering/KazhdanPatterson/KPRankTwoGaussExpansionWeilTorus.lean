import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalSections

/-! # The inducing torus in the rank-two Weil cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open Langlands.ClassFieldTheory.Global (exponentMod localPowers)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot 3) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
local notation "H" => WeilHilbertSymbol.kpNumberFieldPlacePairing hζ
local notation "O" => kpNumberFieldIntegralRings (K := K)


include hcoeff in
/-- Outside `S`, an element over the diagonal torus outside the local inducing torus has a
nontrivial commutator with a lifted integral diagonal element. -/
theorem exists_separating (S : Finset (FinitePlace K)) (htame : ∀ v ∉ S,
      Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    {v : FinitePlace K} (hv : v ∉ S)
    {m : ((D).localCocycle (.inl v)).Extension} {t : Fin 2 → (placeCompletion K (.inl v))ˣ}
    (hm : projection _ m = diagonalMatrixUnits _ t)
    (hmT : m ∉ kpRankTwoWhittakerLocalTorus (D) S (.inl v)) :
    ∃ k : ((D).localCocycle (.inl v)).Extension, k ∈ (D).liftedLevel (.inl v) ∧
      k ∈ kpRankTwoWhittakerLocalTorus (D) S (.inl v) ∧
        ∃ ζ : rootsOfUnity n K, ζ ≠ 1 ∧ ⁅m, k⁆ = inl _ ζ := by
  have htv := htame v hv
  have hcoord : t ∉ kpRankTwoWhittakerTorusCoordinates n S (.inl v) := fun ht =>
    hmT ((mem_localTorus_iff (D) S _ m).mpr ⟨t, ht, hm⟩)
  rw [mem_coordinates_inl_of_not_mem S hv] at hcoord
  push Not at hcoord
  obtain ⟨i, hi⟩ := hcoord
  have hne : ∃ a : Kˣ, v.valuation K (a : K) = 1 ∧
      H (.inl v) (KPRankTwoGaussFactor.mapPlaceUnit (.inl v) a) (t i) ≠ 1 := by
    by_contra hcon
    push Not at hcon
    exact hi (mem_exponentMod_ker_of_pairing hζ htv (t i) hcon)
  obtain ⟨a, ha, hHa⟩ := hne
  set b := KPRankTwoGaussFactor.mapPlaceUnit (.inl v) a
  have hbU := mapPlaceUnit_mem_units ha
  have hbE := mapPlaceUnit_mem_exponentMod_ker (n := n) ha
  have h1U : (1 : (placeCompletion K (.inl v))ˣ) ∈ (O (.inl v)).toSubmonoid.units :=
    Subgroup.one_mem _
  have h1E : Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom
      (1 : (placeCompletion K (.inl v))ˣ) ∈ (exponentMod v n).ker := by
    rw [show Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom
      (1 : (placeCompletion K (.inl v))ˣ) = 1 from map_one _]
    exact Subgroup.one_mem _
  fin_cases i
  · let w : Fin 2 → (placeCompletion K (.inl v))ˣ := ![1, b]
    refine ⟨sectionMap _ (diagonalMatrixUnits _ w), sectionMap_diag_mem_liftedLevel' (D)
      (.inl v) htv (fun j => by fin_cases j; exacts [h1U, hbU]), ?_, ?_⟩
    · refine (mem_localTorus_iff (D) S _ _).mpr ⟨w, ?_, rfl⟩
      rw [mem_coordinates_inl_of_not_mem S hv]
      intro j
      fin_cases j; exacts [h1E, hbE]
    · refine ⟨(H (.inl v) b (t 0))⁻¹, by simpa using hHa, ?_⟩
      rw [torus_commutator hζ hc ρ hJ s hs hcoeff (.inl v) hm rfl]
      congr 1
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_one, MonoidHom.one_apply, div_one]
      exact pairing_swap hζ _ b (t 0)
  · let w : Fin 2 → (placeCompletion K (.inl v))ˣ := ![b, 1]
    refine ⟨sectionMap _ (diagonalMatrixUnits _ w), sectionMap_diag_mem_liftedLevel' (D)
      (.inl v) htv (fun j => by fin_cases j; exacts [hbU, h1U]), ?_, ?_⟩
    · refine (mem_localTorus_iff (D) S _ _).mpr ⟨w, ?_, rfl⟩
      rw [mem_coordinates_inl_of_not_mem S hv]
      intro j
      fin_cases j; exacts [hbE, h1E]
    · refine ⟨(H (.inl v) b (t 1))⁻¹, by simpa using hHa, ?_⟩
      rw [torus_commutator hζ hc ρ hJ s hs hcoeff (.inl v) hm rfl]
      congr 1
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_one, one_div]

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
