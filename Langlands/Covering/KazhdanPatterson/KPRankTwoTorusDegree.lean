import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageJacquet
import Langlands.Covering.KazhdanPatterson.KPTorusFunctionalCoordinates

/-! # Degree and central trace of genuine inducing representations in rank two -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] {n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hσ : ∀ t v : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H 0 t v)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)

include hσ hskew hrad in
/-- For the untwisted cocycle on the rank two torus, the centre lies exactly over the
coordinatewise powers. -/
theorem rankTwo_torus_center :
    Subgroup.center (leviPreimage (singletons 2) σ) =
      (Subgroup.pi Set.univ (fun _ : Fin 2 => (powMonoidHom n : Fˣ →* Fˣ).range)).comap
        (torusUnits σ) := by
  ext y
  change _ ↔ ∀ i ∈ (Set.univ : Set (Fin 2)), ∃ s : Fˣ, s ^ n = torusUnits σ y i
  constructor
  · intro hy i _
    have ht := (mem_center_leviPreimage_iff σ H 0 hσ y).mp hy
    have hp (j : Fin 2) := (hrad _).mp ((mem_torusRadical_iff_coordinate H hskew 0 _).mp ht j)
    simp only [diagonalDeterminant_apply, Fin.prod_univ_two, mul_zero, zero_add, zpow_one] at hp
    fin_cases i
    · simpa using hp 1
    · simpa using hp 0
  · intro hy
    choose s hs using fun i => hy i (Set.mem_univ _)
    exact mem_center_of_torusUnits_eq_pow σ (s := s) (funext hs)

namespace KPPrincipalSeriesCharacter

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (P : KPPrincipalSeriesCharacter σ D ε) (hn : (n : F) ≠ 0)

include hσ hskew hrad hn in
/-- The inducing space has degree equal to the number of power classes of field units. -/
theorem rankTwo_torus_finrank :
    letI := D.topology
    Module.finrank ℂ P.torusRepresentation.obj.obj = (powMonoidHom n : Fˣ →* Fˣ).range.index := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear 2 F) := LocalFieldTopology.generalLinear_t2Space F 2
  let : NonarchimedeanGroup (GeneralLinear 2 F) := LocalFieldTopology.generalLinear_nonarchimedean F 2
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := leviPreimage (singletons 2) σ
  let : T2Space M := inferInstanceAs (T2Space (leviPreimage (singletons 2) σ))
  let : NonarchimedeanGroup M := subgroupNonarchimedean (leviPreimage (singletons 2) σ)
  have hN := isHeisenbergType_leviPreimage_singletons σ hn
  have hLag := isLagrangian_of_isMaximalCommutative σ P.maximal
  have hInj := injective_comp_inclusion_range_leviCoefficientInclusion σ ε
    (fun a => P.maximal.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a)) P.character
    P.coefficient (hN.le_of_isLagrangian hLag)
  have : P.subgroup.FiniteIndex := P.subgroup_finiteIndex hn
  let e := smoothInducedLagrangianEquiv hN hLag P.character hInj P.continuous_character
  refine e.toLinearEquiv.finrank_eq.trans ?_
  change Module.finrank ℂ (Representation.coindV P.subgroup.subtype
    (characterRepresentation P.character)) = _
  rw [BushnellKutzko.finrank_coind_of_finiteIndex, Module.finrank_self, mul_one]
  have he := index_center_eq_sq hN hLag
  rw [rankTwo_torus_center H hσ hskew hrad, Subgroup.index_comap_of_surjective _
    (torusUnits_surjective σ), Subgroup.index_pi, Fin.prod_univ_two, ← sq] at he
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) he.symm

variable (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

/-- The two ordinary inducing characters read off from the central power sections. -/
def rankTwoParameter (i : Fin 2) : Fˣ →* ℂˣ :=
  kpCoordinatePowerCharacter σ H 0 n hA hσ P.centralCharacter i

include hn in
/-- Each parameter is smooth. -/
theorem rankTwoParameter_open (i : Fin 2) :
    IsOpen ((P.rankTwoParameter H hσ hA i).ker : Set Fˣ) := by
  let : TopologicalSpace σ.Extension := D.topology
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.units_locallyCompactSpace F
  have := LocalFieldTopology.units_totallyDisconnectedSpace F
  have : NonarchimedeanGroup Fˣ := by
    refine ⟨fun U hU => ?_⟩
    obtain ⟨K, _, hK⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig _).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨K, hK⟩
  have hc : Continuous P.centralCharacter :=
    P.continuous_character.comp (continuous_subtype_val.subtype_mk _)
  exact isOpen_ker_of_continuous_complex_character _ (hc.comp
    ((continuous_kpTorusPowerSection σ H 0 hA hσ D hn).comp
      (continuous_mulSingle (A := fun _ : Fin 2 => Fˣ) i)))

/-- The ordinary inducing characters are trivial on the roots of unity of order dividing `n`. -/
theorem rankTwoParameter_root (i : Fin 2) (z : rootsOfUnity n F) :
    P.rankTwoParameter H hσ hA i z.val = 1 := by
  rw [rankTwoParameter, kpCoordinatePowerCharacter_apply]
  have hz : kpTorusPowerSection σ H 0 n hA hσ (Pi.mulSingle i z.val) = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    rw [kpTorusPowerSection_apply_coe, ← Pi.mulSingle_pow, show z.val ^ n = 1 from z.property,
      Pi.mulSingle_one, map_one]
    rfl
  rw [hz, map_one]

/-- Evaluation on a diagonal power separates into the two parameter values. -/
theorem rankTwoParameter_mul (d : Fin 2 → Fˣ) :
    P.centralCharacter (kpTorusPowerSection σ H 0 n hA hσ d) =
      P.rankTwoParameter H hσ hA 0 (d 0) * P.rankTwoParameter H hσ hA 1 (d 1) := by
  simp only [rankTwoParameter, kpCoordinatePowerCharacter_apply, ← map_mul]
  congr 2
  funext i
  fin_cases i <;> simp

include hskew hrad hn in
/-- Trace of the genuine inducing representation at the distinguished lift of a diagonal
power. -/
theorem rankTwo_torus_trace (d : Fin 2 → Fˣ) :
    letI := D.topology
    LinearMap.trace ℂ P.torusRepresentation.obj.obj
      (P.torusRepresentation.obj.representation (kpTorusPowerSection σ H 0 n hA hσ d).val) =
    ((powMonoidHom n : Fˣ →* Fˣ).range.index : ℂ) *
      ((P.rankTwoParameter H hσ hA 0 (d 0) : ℂ) * (P.rankTwoParameter H hσ hA 1 (d 1) : ℂ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : FiniteDimensional ℂ P.torusRepresentation.obj.obj := P.finiteDimensional_torusRepresentation hn
  have he (z : Subgroup.center (leviPreimage (singletons 2) σ)) :
      P.torusRepresentation.obj.representation z.val = (P.centralCharacter z : ℂ) •
        (1 : Module.End ℂ P.torusRepresentation.obj.obj) :=
    LinearMap.ext (P.torusRepresentation_apply_center z)
  rw [he, map_smul, LinearMap.trace_one, smul_eq_mul, P.rankTwo_torus_finrank H hσ hskew hrad hn,
    P.rankTwoParameter_mul H hσ hA, Units.val_mul, mul_comm]

end KPPrincipalSeriesCharacter

end Langlands.KazhdanPatterson
