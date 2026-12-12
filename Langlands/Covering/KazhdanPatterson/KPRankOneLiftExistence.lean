import Langlands.Covering.KazhdanPatterson.KPSquareIntegrableLiftExistenceStatement
import Langlands.Covering.KazhdanPatterson.KPLiftCentralCharacters
import Langlands.Covering.KazhdanPatterson.KPRankOneGenuineDegree
import Langlands.Covering.KazhdanPatterson.KPRankOneLiftNormalization
import Langlands.Covering.KazhdanPatterson.KPDiagonalStarSign
import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningProof
import Langlands.BaseChange.GeneralLinearConjugationInduction
import Mathlib.RingTheory.SimpleModule.Rank

/-! # The prescribed unitary character lift in rank one -/

namespace Langlands.KazhdanPatterson

open MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GeneralLinear (scalar determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open Langlands.Classification (HasScalarCharacter)
open JacquetLanglands (hasCharacterValue_trace isAdmissible_of_finiteDimensional)

attribute [local instance] trivialCoefficientAction

section Fiber

variable {F : Type} [Field F] {n : ℕ} [NeZero n]

private theorem det_scalar_one (a : Fˣ) : determinant (scalar a : GeneralLinear 1 F) = a := by
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one]

/-- In rank one the power fibre over `x ^ n` has `n` points. -/
theorem kpRankOne_finsum_power_fiber (hζ : (primitiveRoots n F).Nonempty)
    (x : GeneralLinear 1 F) (f : GeneralLinear 1 F → ℂ) (z : ℂ)
    (hf : ∀ t, t ^ n = x ^ n → f t = z) :
    (∑ᶠ (t : GeneralLinear 1 F) (_ : t ^ n = x ^ n), f t) = (n : ℂ) * z := by
  classical
  let : Fintype (rootsOfUnity n F) := Fintype.ofFinite _
  let g : rootsOfUnity n F → GeneralLinear 1 F := fun a => scalar (a.val * determinant x)
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    apply mul_right_cancel (b := determinant x)
    simpa only [g, det_scalar_one] using congrArg determinant hab
  let s := Finset.univ.image g
  have hs (t : GeneralLinear 1 F) : t ^ n = x ^ n ↔ t ∈ s := by
    simp only [s, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ht
      have he : determinant t ^ n = determinant x ^ n := by rw [← map_pow, ht, map_pow]
      refine ⟨⟨determinant t / determinant x, ?_⟩, ?_⟩
      · change (determinant t / determinant x) ^ n = 1
        rw [div_pow, he, div_self']
      · change scalar (determinant t / determinant x * determinant x) = t
        rw [div_mul_cancel, RankinSelberg.scalar_determinant_rankOne]
    · rintro ⟨a, rfl⟩
      change scalar (a.val * determinant x) ^ n = x ^ n
      rw [← map_pow, mul_pow, show a.val ^ n = 1 from a.property, one_mul, ← map_pow,
        RankinSelberg.scalar_determinant_rankOne]
  obtain ⟨ζ, hζ⟩ := hζ
  have hc : s.card = n := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact ((mem_primitiveRoots (NeZero.pos n)).mp hζ).card_rootsOfUnity
  rw [finsum_cond_eq_sum_of_cond_iff f (t := s) (fun {_} _ => hs _),
    Finset.sum_congr rfl (fun t ht => hf t ((hs t).mpr ht)), Finset.sum_const, hc, nsmul_eq_mul]

private theorem rankOne_line {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear 1 F) W) (hi : π.IsIrreducible)
    (ω : Fˣ →* ℂˣ) (hω : HasScalarCharacter π scalar ω) :
    Module.finrank ℂ W = 1 ∧ ∀ t, π t = (ω (determinant t) : ℂ) • 1 := by
  have hact (t : GeneralLinear 1 F) : π t = (ω (determinant t) : ℂ) • 1 := by
    ext v
    change π t v = (ω (determinant t) : ℂ) • v
    simpa only [RankinSelberg.scalar_determinant_rankOne] using hω (determinant t) v
  refine ⟨?_, hact⟩
  let : IsSimpleOrder (Subrepresentation π) := hi
  rw [← isSimpleModule_iff_finrank_eq_one, isSimpleModule_iff]
  let e : Subrepresentation π ≃o Submodule ℂ W :=
    { toFun := Subrepresentation.toSubmodule
      invFun := fun S => ⟨S, fun t v hv => by rw [hact]; exact S.smul_mem _ hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.symm.isSimpleOrder

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem rankOne_delta (t x : GeneralLinear 1 F) :
    kpWeylDiscriminantFactor t = kpWeylDiscriminantFactor x := by
  have h := BaseChange.weylDiscriminant_scalar_mul (determinant (t * x⁻¹)) x
  rw [RankinSelberg.scalar_determinant_rankOne, inv_mul_cancel_right] at h
  rw [kpWeylDiscriminantFactor, h, kpWeylDiscriminantFactor]

/-- The corrected star map is a central scalar power lift everywhere in rank one. -/
theorem kpRankOne_star (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : CentralTwoCocycle (GeneralLinear 1 F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hK : ∀ t u : Fin 1 → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (x : GeneralLinear 1 F) : kpTwistedStarMap hn K H c x =
      scalarPowerLift (K.pointwiseMul (determinantTwist H c)) n (determinant x) := by
  have h := kpTwistedStarMap_diagonalUnits hn hζ hA K H c hH hK (fun _ => determinant x)
    (fun _ _ _ => Subsingleton.elim _ _)
  rw [diagonalUnits_const_eq_scalar, RankinSelberg.scalar_determinant_rankOne] at h
  rw [h, scalarPowerLift, ← diagonalUnits_const_eq_scalar]
  rfl

end Fiber

private theorem rankOne_normalized_sum {n d : ℕ} [NeZero n] {C : ℝ}
    (hc : C * d = n) (δ z : ℂ) :
    δ * (z * d) = (C : ℂ)⁻¹ * ((n : ℂ) * (δ * z)) := by
  have h : (C : ℂ) * d = n := by exact_mod_cast hc
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hC := left_ne_zero_of_mul (h.symm ▸ hn : (C : ℂ) * d ≠ 0)
  rw [← h, mul_assoc (C : ℂ), inv_mul_cancel_left₀ hC]
  ring

/-- The prescribed unitary character lift for `GL₁` with both choices of Hilbert pairing. -/
def KPRankOneLiftExistenceStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    let r : ℕ := 1
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      steinbergKPCocycle hc ψ n hn hA H 0
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      K.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (ω : Fˣ →* ℂˣ) (ωt : Subgroup.center G.Extension →* ℂˣ),
    (∀ a : rootsOfUnity n F, ωt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) →
    (∀ z : Fˣ, ωt ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = ω z) →
    (∀ z : Fˣ, ‖((ω z : ℂˣ) : ℂ)‖ = 1) →
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    let Rep := KPGenuineSmoothRep.{0, 0} G D.topology ε
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W),
      π.IsIrreducible → JacquetLanglands.IsEssentiallySquareIntegrable π →
      HasScalarCharacter π GeneralLinear.scalar ω →
      ∃ L : Rep, L.obj.IsIrreducible ∧
        (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) ∧
        HasScalarCharacter L.obj.representation (Subgroup.center G.Extension).subtype ωt ∧
        IsKPCharacterLift hn K H c D ε L.obj.representation π

/-- Construct the representation by smooth Heisenberg induction and evaluate the
character identity by traces on scalar elements. -/
theorem kpRankOneLiftExistence : KPRankOneLiftExistenceStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH r c hc ψ hψ K G D ε ω ωt hε hcomp hω
  let : TopologicalSpace G.Extension := D.topology
  let : IsTopologicalGroup G.Extension := D.isTopologicalGroup
  dsimp only
  intro W _ _ π hi hs hact
  obtain ⟨hsq, ho⟩ := squareIntegrable_of_unitary_scalarCharacter (by decide : 0 < 1) hi hs hact hω
  have hot := isOpen_ker_of_scalarPowerLift_compatibility G hA hcomp D (by decide : 0 < 1) hn ho
  obtain ⟨L, hirr, hcen, hfin, hdeg⟩ := kpRankOneGenuineDegree F n hn G D ε ωt hε hot
  refine ⟨L, hirr, fun μ _ => kpRankOne_essentiallySquareIntegrableModuloCenter G D hn μ L.obj hirr,
    hcen, ?_⟩
  have hskew := hilbertNormResiduePairing_skew hζ hH
  have hinv (a b : Fˣ) : H⁻¹ a b * H⁻¹ b a = 1 := by
    change (H a b)⁻¹ * (H b a)⁻¹ = 1
    rw [← hskew a b, mul_inv_cancel]
  have hK (t u : Fin 1 → Fˣ) : K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun i => hψ (TypeARoot.simple i)) hinv t u
  have hG (t u : Fin 1 → Fˣ) : G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
    dsimp only [G]
    rw [CentralTwoCocycle.pointwiseMul_apply, hK, determinantTwist_apply,
      determinant_diagonalUnits, determinant_diagonalUnits,
      torusPairing_apply, zpow_zero, mul_one, torusPairing_apply]
    rfl
  have hnorm := kpRankOneLiftNormalization F n hζ hn G H c hG hskew
    (hilbertNormResiduePairing_radical hζ hH) _ hdeg
  have hstar := kpRankOne_star hζ hn hA K H c hH hK
  obtain ⟨hline, hlin⟩ := rankOne_line π hi ω hact
  have : FiniteDimensional ℂ W := Module.finite_of_finrank_eq_succ hline
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space (GeneralLinear 1 F) := LocalFieldTopology.generalLinear_t2Space F 1
  let : LocallyCompactSpace (GeneralLinear 1 F) := LocalFieldTopology.generalLinear_locallyCompactSpace F 1
  let : TotallyDisconnectedSpace (GeneralLinear 1 F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 1
  let : T2Space G.Extension := D.t2Space
  let : LocallyCompactSpace G.Extension := D.locallyCompactSpace
  let : TotallyDisconnectedSpace G.Extension := D.totallyDisconnectedSpace
  have hadm := isAdmissible_of_finiteDimensional L.obj.isSmooth
  refine ⟨hirr, L.property, hi, hadm, hsq.isAdmissible, ?_⟩
  intro x _
  refine ⟨(ω (determinant x) : ℂ) * Module.finrank ℂ L.obj,
    fun t => (ω (determinant t) : ℂ), ?_, ?_, ?_⟩
  · have hval := hasCharacterValue_trace L.obj.representation hadm (kpTwistedStarMap hn K H c x)
    have he : L.obj.representation (kpTwistedStarMap hn K H c x) =
        (ω (determinant x) : ℂ) • 1 := by
      rw [hstar, ← hcomp]
      exact LinearMap.ext (hcen ⟨_, scalarPowerLift_mem_center G n hA (determinant x)⟩)
    rw [he, map_smul, smul_eq_mul, LinearMap.trace_one] at hval
    exact hval
  · intro t _
    have hval := hasCharacterValue_trace π hsq.isAdmissible t
    rw [hlin, map_smul, smul_eq_mul, LinearMap.trace_one, hline, Nat.cast_one, mul_one] at hval
    exact hval
  · rw [kpRankOne_finsum_power_fiber hζ x _
      ((kpWeylDiscriminantFactor (x ^ n) : ℂ) * (ω (determinant x) : ℂ))]
    · exact rankOne_normalized_sum hnorm _ _
    · intro t ht
      have he : determinant t ^ n = determinant x ^ n := by rw [← map_pow, ht, map_pow]
      have hp : scalarPowerLift G n (determinant t) = scalarPowerLift G n (determinant x) := by
        rw [scalarPowerLift, scalarPowerLift, he]
      have hw : ω (determinant t) = ω (determinant x) := by
        rw [← hcomp, ← hcomp]
        exact congrArg ωt (Subtype.ext hp)
      have hratio : kpTwistedStarLiftRatio hn K H c x t = 1 := by
        rw [kpTwistedStarLiftRatio, hstar, hstar, hp, mul_inv_cancel]
        rfl
      dsimp only
      rw [rankOne_delta t (x ^ n), hw, hratio, map_one, Units.val_one, mul_one]

end Langlands.KazhdanPatterson
