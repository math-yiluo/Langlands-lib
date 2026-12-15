import Langlands.Covering.KazhdanPatterson.KPFixedCentreDegreeResidues
import Langlands.Covering.KazhdanPatterson.KPTupleLinearCharacter
import Langlands.Covering.KazhdanPatterson.KPTupleRootSum
import Langlands.BaseChange.GeneralLinearSchwartzWeightsCartan

/-! # Tame tuple transfer with arbitrary centre degree -/

noncomputable section

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson

/-- Index computed by normalized order on the diagonal torus. -/
def kpTameInductionDegree (r n : ℕ) (c : ℤ) : ℕ :=
  Nat.card (KPWhittakerLatticeQuotient r n c)

section Degree

open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {r n : ℕ} [NeZero n] {c : ℤ}
namespace KPPrincipalSeriesCharacter
variable {s : ℕ}

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (P : KPPrincipalSeriesCharacter σ D ε) (hn : (n : F) ≠ 0)

include hn in
theorem tame_torus_finrank_eq_degree (hP : P.subgroup = kpTameInducingSubgroup σ c) :
    letI := D.topology
    Module.finrank ℂ P.torusRepresentation.obj.obj = kpTameInductionDegree (s + 1) n c := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear (s + 1) F) := LocalFieldTopology.generalLinear_t2Space F (s + 1)
  let : NonarchimedeanGroup (GeneralLinear (s + 1) F) := LocalFieldTopology.generalLinear_nonarchimedean F (s + 1)
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := leviPreimage (singletons (s + 1)) σ
  let : T2Space M := inferInstanceAs (T2Space (leviPreimage (singletons (s + 1)) σ))
  let : NonarchimedeanGroup M := subgroupNonarchimedean (leviPreimage (singletons (s + 1)) σ)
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
  rw [hP]
  exact Nat.card_congr (kpWhittakerTameTorusQuotientEquiv c σ)

include hn in
theorem tame_torus_trace_degree (hP : P.subgroup = kpTameInducingSubgroup σ c)
    (z : Subgroup.center (leviPreimage (singletons (s + 1)) σ)) :
    letI := D.topology
    LinearMap.trace ℂ P.torusRepresentation.obj.obj (P.torusRepresentation.obj.representation z.val) =
      (kpTameInductionDegree (s + 1) n c : ℂ) * (P.centralCharacter z : ℂ) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : FiniteDimensional ℂ P.torusRepresentation.obj.obj := P.finiteDimensional_torusRepresentation hn
  have he : P.torusRepresentation.obj.representation z.val = (P.centralCharacter z : ℂ) •
      (1 : Module.End ℂ P.torusRepresentation.obj.obj) :=
    LinearMap.ext (P.torusRepresentation_apply_center z)
  rw [he, map_smul, LinearMap.trace_one, smul_eq_mul, tame_torus_finrank_eq_degree P hn hP,
    mul_comm]

end KPPrincipalSeriesCharacter

/-- On a diagonal power the central trace of the tame inducing representation
is the product of the linear characters multiplied by its degree. -/
theorem IsKPTameTupleSeries.torus_trace_degree
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
    {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    {P : KPPrincipalSeriesCharacter σ D ε} (hn : (n : F) ≠ 0)
    {p : ℕ} [Fact p.Prime] {E : PadicField.{0} p} {e : E.Carrier ≃+* F}
    {H : Fˣ →* Fˣ →* rootsOfUnity n F} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
    {hσ : ∀ a b : Fin (r+1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b}
    {z : Fin (r+1) → ℂˣ} (hP : IsKPTameTupleSeries E e σ D H c hA hσ ε z P)
    (t : Fin (r+1) → Fˣ) :
    letI := D.topology
    LinearMap.trace ℂ P.torusRepresentation.obj.obj
      (P.torusRepresentation.obj.representation (kpTorusPowerSection σ H c n hA hσ t).val) =
      (kpTameInductionDegree (r+1) n c : ℂ) * ∏ j, (kpTransportCharacter E e (z j) (t j) : ℂ) := by
  let := D.topology
  rw [P.tame_torus_trace_degree hn hP.1.1, hP.2]
  simp [kpTupleCharacter, Units.coe_prod]

end Degree

section Star


open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands KTheory BaseChange
open NormalizedTwoCocycle.Extension (projection sectionMap)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n k : ℕ}
variable [NeZero n] (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
  (K : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hK : ∀ t u : Fin (r+1) → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)

local notation "σ" => K.pointwiseMul (determinantTwist (r := r+1) H c)

variable {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist (r := r+1) H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {P : KPPrincipalSeriesCharacter (K.pointwiseMul (determinantTwist (r := r+1) H c)) D ε}
  {p : ℕ} [Fact p.Prime] {E : PadicField.{0} p}
  {e : E.Carrier ≃+* F} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {hσ : ∀ a b : Fin (r+1) → Fˣ,
    (K.pointwiseMul (determinantTwist (r := r+1) H c)) (diagonalUnits a, diagonalUnits b) = torusPairing H c a b}
  {z : Fin (r+1) → ℂˣ}

include hH hK in
/-- Compute the genuine character using any complete list of torus classes
for the regular power, with simultaneous diagonalizations of its root. -/
theorem IsKPTameTupleSeries.inducedStar_degree (hP : IsKPTameTupleSeries E e σ D H c hA hσ ε z P)
    (x : GeneralLinear (r+1) F) (hr : IsRegularSemisimple (x ^ n))
    (d : Fin k → Fin (r+1) → Fˣ)
    (hd : IsLeviClassSystem (singletons (r+1)) (x ^ n) (fun j => singletonLevi F (d j ^ n)))
    (g : Fin k → GeneralLinear (r+1) F) (hg : ∀ j, (g j)⁻¹ * x * g j = diagonalUnits (d j)) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    HasCharacterValue (P.principalSeries hn).obj.representation
      (P.isAdmissible_principalSeries hn) (kpTwistedStarMap hn K H c x)
      ((kpTameInductionDegree (r+1) n c : ℂ) * kpTupleLeviSum (fun i => kpTransportCharacter E e (z i)) d n) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have : LocallyCompactSpace (leviPreimage (singletons (r+1)) σ) :=
    (kpParabolicTriple σ D hn (singletons (r+1))).closed_M.locallyCompactSpace
  have := P.finiteDimensional_torusRepresentation hn
  have hg' (j) : (g j)⁻¹ * x ^ n * g j = diagonalUnits (d j ^ n) := by
    rw [map_pow, ← hg]
    simpa only [inv_inv] using (conj_pow (a := (g j)⁻¹) (b := x) (i := n)).symm
  let a := fun j => (kpTameInductionDegree (r+1) n c : ℂ) * ∏ i, (kpTransportCharacter E e (z i) (d j i) : ℂ)
  have hs : (kpTameInductionDegree (r+1) n c : ℂ) * kpTupleLeviSum (fun i => kpTransportCharacter E e (z i)) d n =
      ∑ j, relativeDiscriminantWeight (singletons (r+1)) (singletonLevi F (d j ^ n)) * a j := by
    rw [kpTupleLeviSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hs]
  refine kpCoverInducedCharacterFormula F n hn (r+1) (Nat.succ_pos r) (singletons (r+1))
    σ D ε P.torusRepresentation (P.isAdmissible_torusRepresentation hn) (x ^ n) hr _
    (projection_kpTwistedStarMap hn K H c x) k _ hd g
    (fun j => (hg' j).trans (leviEmbedding_singletonLevi_eq_diagonalUnits _).symm) a ?_
  intro j
  have hi := (kp_isRegularSemisimple_diagonalUnits_iff (d j ^ n)).mp
    ((hg' j) ▸ isRegularSemisimple_conj hr (g j))
  have he : (sectionMap σ (g j))⁻¹ * kpTwistedStarMap hn K H c x * sectionMap σ (g j) =
      ((kpTorusPowerSection σ H c n hA hσ (d j)).val : (σ).Extension) := by
    rw [← kpTwistedStarMap_conj hn K H c, hg, kpTwistedStarMap_diagonalUnits hn hζ hA K H c hH hK _ hi,
      kpTorusPowerSection_apply_coe]
  have ht := hasCharacterValue_trace P.torusRepresentation.obj.representation
    (P.isAdmissible_torusRepresentation hn) (kpTorusPowerSection σ H c n hA hσ (d j)).val
  rw [hP.torus_trace_degree hn] at ht
  convert ht using 1
  exact Subtype.ext he

end Star

section Fibre

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands KTheory BaseChange InducedLift
open NormalizedTwoCocycle.Extension (sectionMap)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] {r n k : ℕ}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem kpCharacterLiftConstant_of_tame (c : ℤ)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1) :
    kpCharacterLiftConstant F r n c = (kpCenterDegree r n c : ℝ) := by
  let A := LocalField.residueNormalizedAbsoluteValue F
  have hle (k : ℕ) : A (k : F) ≤ 1 :=
    residueNormalizedAbsoluteValue_le_one_of_mem_integer (natCast_mem _ k)
  have hd : A (kpCenterDegree r n c : F) = 1 := by
    refine le_antisymm (hle _) ?_
    obtain ⟨k, hk⟩ := kpCenterDegree_dvd r n c
    calc
      1 = A (n : F) := hn1.symm
      _ = A (kpCenterDegree r n c : F) * A (k : F) := by
        rw [← map_mul, ← Nat.cast_mul, ← hk]
      _ ≤ _ := mul_le_of_le_one_right (A.nonneg _) (hle k)
  change LocalField.residueNormalizedAbsoluteValue F (kpCenterDegree r n c : F) = 1 at hd
  simp [kpCharacterLiftConstant, kpLocalDegreeFactor, hd, hn1]

variable [NeZero n] (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
  (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hK : ∀ t u : Fin r → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
  {a : GeneralLinear r F} (ha : IsRegularSemisimple a) (C : KPTupleRootClasses n k a)
  (s t : {x : GeneralLinear r F // x ^ n = a})

include ha hH hK in
/-- The sum of ordinary tuple values over the fibre agrees with the genuine
value after the respective Weyl and degree normalizations. -/
theorem KPTupleRootClasses.lift_sum_degree (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (q : ℂ) (hq : (kpCenterDegree r n c : ℂ) * q = (n : ℂ) ^ r)
    (χ : Fin r → Fˣ →* ℂˣ) (hχ : ∀ i u v, u ^ n = v ^ n → χ i u = χ i v)
    (b : GeneralLinear r F → ℂ) (hb : ∀ u : {x : GeneralLinear r F // x ^ n = a}, b u.val = kpTupleLeviSum χ (C.d u) 1) :
    (kpWeylDiscriminantFactor a : ℂ) * (q * kpTupleLeviSum χ (C.d s) n) =
      ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ) *
        ∑ᶠ (x : GeneralLinear r F) (_ : x ^ n = a),
          (kpWeylDiscriminantFactor x : ℂ) * b x *
            (ε.val (kpTwistedStarLiftRatio hn K H c s.val x) : ℂ) := by
  classical
  have hc := kpCharacterLiftConstant_of_tame (r := r) c hn1
  have hd : (kpCenterDegree r n c : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_dvd_of_pos (kpCenterDegree_dvd r n c) (NeZero.pos n)).ne'
  let T := {x : GeneralLinear r F // x ^ n = a}
  let : Fintype T := @Fintype.ofFinite _ (InducedLift.power_fibre (n := n) ha).1
  rw [hc, Complex.ofReal_natCast, InducedLift.root_sum (n := n) (a := a)
    (fun x => (kpWeylDiscriminantFactor x : ℂ) * b x *
      (ε.val (kpTwistedStarLiftRatio hn K H c s.val x) : ℂ)), mul_left_comm,
    kpTupleLeviSum_weight χ _ _ ha C.g (fun j => by
      rw [map_pow, ← C.conj, pow_conjugate, s.property])]
  have he (u : T) : (kpWeylDiscriminantFactor u.val : ℂ) * b u.val = kpTupleNumerator χ (C.d s) := by
    rw [hb u, kpTupleLeviSum_weight χ _ _ ((InducedLift.power_fibre (n := n) ha).2 _ u.property)
      C.g (fun j => by rw [pow_one, C.conj])]
    refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
    rw [hχ i _ _ (show C.d u j i ^ n = C.d s j i ^ n from congrFun (C.pow_eq s u j) i)]
  simp only [he]
  cases isEmpty_or_nonempty (Fin k) with
  | inl h => simp [kpTupleNumerator]
  | inr h =>
    have hr (u : T) : kpTwistedStarLiftRatio hn K H c s.val u.val = 1 := by
      rw [kpTwistedStarLiftRatio, C.star_eq hn hζ K H c hH hK ha s u h.some, mul_inv_cancel]
      rfl
    simp only [hr, map_one, Units.val_one, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    rw [C.card s h.some hζ, Nat.cast_pow, ← hq, mul_assoc, inv_mul_cancel_left₀ hd]

end Fibre

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands KTheory BaseChange
open NormalizedTwoCocycle.Extension (projection sectionMap)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n k : ℕ}

open Langlands.Unramified PadicField.TopologicalData
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
variable [NeZero n] (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
  (K : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hK : ∀ t u : Fin (r+1) → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)

local notation "σ" => K.pointwiseMul (determinantTwist (r := r+1) H c)

variable {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist (r := r+1) H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {P : KPPrincipalSeriesCharacter (K.pointwiseMul (determinantTwist (r := r+1) H c)) D ε}
  {p : ℕ} [Fact p.Prime] {E : PadicField.{0} p}
  {e : E.Carrier ≃+* F} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {hσ : ∀ a b : Fin (r+1) → Fˣ,
    (K.pointwiseMul (determinantTwist (r := r+1) H c)) (diagonalUnits a, diagonalUnits b) = torusPairing H c a b}
  {z : Fin (r+1) → ℂˣ}

include hH hK in
/-- Tame tuple transfer for arbitrary centre degree. -/
theorem IsKPTameTupleSeries.characterLift_degree (hP : IsKPTameTupleSeries E e σ D H c hA hσ ε z P)
    (he : Continuous e) (he' : Continuous e.symm)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hi : (kpTupleLinearSeries E e z).IsIrreducible) :
    letI := D.topology
    (P.principalSeries hn).obj.IsIrreducible →
    IsKPCharacterLift hn K H c D ε (P.principalSeries hn).obj.representation
      (kpTupleLinearSeries E e z) := by
  classical
  let := D.topology
  intro ht
  refine ⟨ht, (P.principalSeries hn).property, hi, P.isAdmissible_principalSeries hn,
    kpTupleLinearSeries_admissible E e he he' z, ?_⟩
  intro x hx
  obtain ⟨m, ⟨C⟩⟩ := exists_kpTupleRootClasses n hx
  let s : {t : GeneralLinear (r+1) F // t ^ n = x ^ n} := ⟨x, rfl⟩
  let χ := fun i => kpTransportCharacter E e (z i)
  let b := fun t : GeneralLinear (r+1) F =>
    if h : t ^ n = x ^ n then kpTupleLeviSum χ (C.d ⟨t, h⟩) 1 else 0
  have hb (u : {t : GeneralLinear (r+1) F // t ^ n = x ^ n}) :
      b u.val = kpTupleLeviSum χ (C.d u) 1 := by
    simp only [b, dite_eq_left u.property]
  refine ⟨_, b, hP.inducedStar_degree hn hζ K H c hH hK x hx (C.d s)
    (C.powers s) C.g (C.conj s), ?_, ?_⟩
  · intro t h
    rw [hb ⟨t, h⟩]
    exact kpTupleLinearSeries_character E e he he' z t ((InducedLift.power_fibre (n := n) hx).2 t h)
      (C.d ⟨t, h⟩) (C.classes ⟨t, h⟩)
  · exact C.lift_sum_degree hn hζ K H c hH hK hx s ε hn1
      (kpTameInductionDegree (r+1) n c) (by
        exact_mod_cast (show kpCenterDegree (r+1) n c * kpTameInductionDegree (r+1) n c =
          n ^ (r+1) by rw [mul_comm]; exact card_kpWhittakerLatticeQuotient_mul_centerDegree)) χ
      (fun i => kpTransportCharacter_eq_of_pow_eq E e (z i)) _ hb

end Langlands.KazhdanPatterson
