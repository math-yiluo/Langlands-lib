import Langlands.Covering.KazhdanPatterson.KPFixedCentreCoverRay
import Langlands.Covering.KazhdanPatterson.KPSphericalLiftUniqueness

/-! # Nonvanishing of covered character values on split contracting rays -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa Unramified BaseChange
open Correspondence JacquetLanglands Conductor KTheory Filter
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel
  heckeFieldLocalField heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup
  heckeGeneralLinearT2 LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField p) {r : ℕ}
local notation "T" => F.canonicalTopologicalData

private theorem often_ne_zero (s : Multiset ℂˣ) (hs : s.card ≠ 0) :
    ∃ᶠ j : ℕ in atTop, (s.map fun z : ℂˣ => (z : ℂ) ^ j).sum ≠ 0 := by
  by_contra hn
  simp only [not_frequently, not_ne_iff] at hn
  obtain ⟨k, hk⟩ := eventually_atTop.1 hn
  have h := kp_card_eq_of_power_traces (s.map fun z => z ^ k) 0 (fun j hj => by
    simpa only [Multiset.map_map, Function.comp_def, Units.val_pow_eq_pow_val, ← pow_mul,
      Multiset.map_zero, Multiset.sum_zero] using hk (k * j) (Nat.le_mul_of_pos_right _ hj))
  exact hs (by simpa using h)

set_option maxHeartbeats 1400000 in
/-- Along every integral direction the ordinary spherical chamber expression
is nonzero at arbitrarily large positive multiples. -/
theorem frequently_kpSphericalChamberTrace_ne_zero {A : AutomorphicObject F r.succPNat}
    (hs : fixedVectors A.obj.representation (sphericalSubgroup F r) ≠ ⊥)
    (ν : Fin (r + 1) → ℤ) :
    ∃ᶠ j : ℕ in atTop, kpSphericalChamberTrace F A.obj.representation (j • ν) ≠ 0 := by
  let ρ := A.obj.representation
  let W := borelJacquetIntegralFixed F (r := r) ρ
  have := kp_borelJacquet_nontrivial F A.obj.isSmooth hs
  let e : W ≃ₗ[ℂ] (singletons (r+1)).JacquetModule ρ :=
    (LinearEquiv.ofEq _ _ (kp_borelJacquetIntegralFixed_eq_top F A.property.1 hs)).trans
      Submodule.topEquiv
  have : Nontrivial W := e.symm.injective.nontrivial
  have hfd := finiteDimensional_borelJacquetIntegralFixed F (r := r) ρ A.property.2
  let m := borelJacquetMultiset F (r := r) ρ
  have hm : m.card ≠ 0 := by
    have h := borelJacquetWeightTrace p F r _ ρ hfd 0
    rw [show Multiplicative.ofAdd (0 : Fin (r+1) → ℤ) = 1 from rfl, map_one, LinearMap.trace_one] at h
    intro h0
    have hzero : borelJacquetMultiset F (r := r) ρ = 0 := Multiset.card_eq_zero.mp h0
    rw [hzero, Multiset.map_zero, Multiset.sum_zero] at h
    exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := W)).ne' :
      (Module.finrank ℂ W : ℂ) ≠ 0) h
  let s := m.map fun z => ∏ i, z i ^ ν i
  refine (often_ne_zero s (by simpa [s] using hm)).mono fun j hj => ?_
  unfold kpSphericalChamberTrace
  refine mul_ne_zero ?_ ?_
  · have hq : 0 < (T).residueCardinality := Nat.zero_lt_one.trans (T).residueCardinality_gt_one
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (zpow_pos (Nat.cast_pos.mpr hq) _)).ne'
  · have eq (z : Fin (r+1) → ℂˣ) : ((∏ i, z i ^ ν i : ℂˣ) : ℂ) ^ j =
        ∏ i, (z i : ℂ) ^ (j • ν) i := by
      simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, Finset.prod_pow, Pi.smul_apply,
        nsmul_eq_mul, mul_comm (j : ℤ), zpow_mul, zpow_natCast]
    simpa only [s, m, ρ, Multiset.map_map, Function.comp_def, eq] using hj

variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} [NeZero n]
  {hn : (n : E) ≠ 0} {K : CentralTwoCocycle (GeneralLinear (r + 1) E) (rootsOfUnity n E)}
  {H : Eˣ →* Eˣ →* rootsOfUnity n E} {c : ℤ}
  {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n E)}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {πt : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
  {π : Representation ℂ (GeneralLinear (r + 1) E) W}

/-- Nonzero covered character values at arbitrarily late powers along a
split star ray. No particular choice of admissibility proof is fixed. -/
abbrev HasKPFrequentStarValues (hn : (n : E) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear (r + 1) E) (rootsOfUnity n E))
    (H : Eˣ →* Eˣ →* rootsOfUnity n E) (c : ℤ)
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c))))
    (πt : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V)
    (d : Fin (r + 1) → Eˣ) : Prop :=
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    ∃ᶠ j : ℕ in atTop, ∃ (ht : IsAdmissible πt) (a : ℂ),
      HasCharacterValue πt ht (kpTwistedStarMap hn K H c (diagonalUnits (d ^ j))) a ∧ a ≠ 0

set_option maxHeartbeats 3000000 in
/-- If the linear representation is spherical, nonzero character values
occur arbitrarily far along the star lifts of a strict diagonal ray. -/
theorem IsKPCharacterLift.frequently_star_ne_zero [CharZero E]
    (e : F.Carrier ≃+* E) (he : Continuous e) (he' : Continuous e.symm)
    (h : IsKPCharacterLift hn K H c D ε πt π) (hζ : (primitiveRoots n E).Nonempty)
    (hA : ∀ a : rootsOfUnity n E, a ^ n = 1)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hK : ∀ t u : Fin (r+1) → Eˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    {A : AutomorphicObject F r.succPNat}
    (hs : fixedVectors A.obj.representation (sphericalSubgroup F r) ≠ ⊥)
    (φ : Representation.Equiv (π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)) A.obj.representation)
    (d : Fin (r + 1) → Eˣ) (hd : StrictAnti (fun i => (T).ord (e.symm (d i : E)))) :
    HasKPFrequentStarValues hn K H c D πt d := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  obtain ⟨_, _, _, ht, hπ, hv⟩ := h
  let ν := fun i => (T).ord (e.symm (d i : E))
  have hf := frequently_kpSphericalChamberTrace_ne_zero F (A := A) hs ν
  refine (hf.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro j ⟨hj, hj'⟩
  have hν : StrictAnti (j • ν) := by
    intro i k hik
    simp only [Pi.smul_apply, nsmul_eq_mul]
    exact mul_lt_mul_of_pos_left (hd hik) (by exact_mod_cast hj')
  let u := Units.mapEquiv e.toMulEquiv
  have hord (t : Fin (r+1) → Eˣ) (ht' : t ^ n = (d ^ j) ^ n) (i) :
      (T).ord (u.symm (t i) : F.Carrier) = (j • ν) i := by
    have hu := congrArg (fun z : Eˣ => ((T).ordUnits (u.symm z)).toAdd) (congrFun ht' i)
    simp only [Pi.pow_apply, map_pow, Int.toAdd_pow] at hu
    have hne : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have hv' := mul_right_cancel₀ hne hu
    rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
    exact hv'
  have hdj : Function.Injective ((d ^ j) ^ n) := by
    intro i k hik
    apply hν.injective
    have ho := hord (d ^ j) rfl
    have heq : (d ^ j) i ^ n = (d ^ j) k ^ n := hik
    have he'' := congrArg (fun z : Eˣ => ((T).ordUnits (u.symm z)).toAdd) heq
    simp only [map_pow, Int.toAdd_pow] at he''
    rw [← ho i, ← ho k]
    exact mul_right_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast NeZero.ne n) he''
  have hr : IsRegularSemisimple (diagonalUnits (d ^ j) ^ n) := by
    rw [← map_pow, kp_isRegularSemisimple_diagonalUnits_iff]
    exact hdj
  obtain ⟨a, b, ha, hb, heq⟩ := hv _ hr
  refine ⟨ht, a, ha, fun hz => ?_⟩
  let g : GeneralLinear (r + 1) F.Carrier ≃ₜ* GeneralLinear (r + 1) E :=
    BaseChange.generalLinearRingEquiv e he he'
  have hconst (t : Fin (r+1) → Eˣ) (ht' : t ^ n = (d ^ j) ^ n) :
      b (diagonalUnits t) = kpSphericalChamberTrace F A.obj.representation (j • ν) := by
    have hc := hb (diagonalUnits t) (by rw [← map_pow, ht', map_pow])
    let x := fun i => u.symm (t i)
    have hg : g (diagonalUnits x) = diagonalUnits t := by
      refine (generalLinearRingEquiv_diagonalUnits e x).trans ?_
      exact congrArg diagonalUnits (funext fun i => u.apply_symm_apply (t i))
    rw [← hg] at hc ⊢
    have hv' := HasCharacterValue.comp_equiv g hc
    apply kp_spherical_character F A.property.2 A.property.1 hs x _ hν (hord t ht')
    exact (hasCharacterValue_iff_of_equivariant (π.comp g.toMonoidHom)
      (isAdmissible_comp_continuousMulEquiv π g hπ) A.obj.representation A.property.2
      φ.toLinearEquiv (fun y v => Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap y v) _ _).mp hv'
  rw [hz, mul_zero, kpSplit_finsum_star hn hζ hA K H c hH hK ε (d ^ j) hdj
    (fun t => (kpWeylDiscriminantFactor t : ℂ) * b t)] at heq
  let := Fintype.ofFinite (rootsOfUnity n E)
  have hc : (kpCharacterLiftConstant E (r+1) n c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kpCharacterLiftConstant_pos E (r+1) n c).ne'
  have hw : (kpSplitDiscriminantSum n (d ^ j) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kpSplitDiscriminantSum_pos _ hdj).ne'
  apply mul_ne_zero (inv_ne_zero hc) (mul_ne_zero hw hj)
  refine Eq.trans ?_ heq.symm
  congr 1
  rw [kpSplitDiscriminantSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => congrArg (_ * ·) (hconst _ (kpSplitRoot_pow _ z)).symm

end Langlands.KazhdanPatterson
