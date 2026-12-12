import Langlands.Covering.KazhdanPatterson.KPCharacterLiftLinearUniquenessStatement
import Langlands.Covering.KazhdanPatterson.KPEllipticStarScalar
import Langlands.Covering.KazhdanPatterson.KPEllipticPowerFiber
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.BaseChange.GeneralLinearConjugationInduction
import Langlands.BaseChange.OrdinaryWeylDifferential

/-! # Comparison of linear character values on elliptic power fibers -/

noncomputable section

namespace Langlands.KazhdanPatterson.EllipticStar

open GeneralLinear GeneralLinear.Iwasawa JacquetLanglands KTheory BaseChange
open NormalizedTwoCocycle.Extension (inl sectionMap projection)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]

private theorem constant_pos (hn : (n : F) ≠ 0) (r : ℕ) (c : ℤ) :
    0 < kpCharacterLiftConstant F r n c := by
  have hd : 0 < kpCenterDegree r n c := Int.gcd_pos_of_ne_zero_left _
    (Int.natCast_ne_zero.mpr (NeZero.ne n))
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hd) (Real.rpow_pos_of_pos
    ((LocalField.residueNormalizedAbsoluteValue F).pos (Nat.cast_ne_zero.mpr hd.ne')) _))
    (Real.rpow_pos_of_pos ((LocalField.residueNormalizedAbsoluteValue F).pos hn) _)

omit [CharZero F] in
private theorem factor_pos {x : GeneralLinear r F} (hx : IsRegularElliptic x) :
    0 < kpWeylDiscriminantFactor x := by
  have h := det_ordinaryWeylDifferential x hx.1
  have hd : weylDiscriminant x ≠ 0 := h.2 ▸ h.1.ne_zero
  exact Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos hd)

variable (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (hr : 0 < r)
  (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ t u : Fin r → Fˣ, (K.pointwiseMul (determinantTwist H c))
    (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (ω : Fˣ →* ℂˣ) (hω : ∀ a : rootsOfUnity n F, ω a.val = 1)

local notation "G" => GeneralLinear r F
local notation "σ" => K.pointwiseMul (determinantTwist H c)

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

include hH hA hσ hω hr in
private theorem sum_eq {W : Type} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ G W} {hπ : IsAdmissible π} (hχ : HasScalarCharacter π scalar ω)
    {x : G} (hx : IsRegularElliptic x) (hp : IsRegularSemisimple (x ^ n))
    (hR : kpRootSumDiscriminant x.val ≠ 0) (S : Finset G) (hS : ∀ t, t ∈ S ↔ t ^ n = x ^ n)
    (b : G → ℂ) (hb : ∀ t : G, t ^ n = x ^ n → HasCharacterValue π hπ t (b t)) :
    (∑ᶠ (t : G) (_ : t ^ n = x ^ n),
      (kpWeylDiscriminantFactor t : ℂ) * b t * (ε.val (kpTwistedStarLiftRatio hn K H c x t) : ℂ)) =
        (S.card : ℂ) * ((kpWeylDiscriminantFactor x : ℂ) * b x) := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    have he := (hS t).mp ht
    rw [finsum_eq_if, ite_eq_left he]
    obtain ⟨a, rfl⟩ := eq_scalar_mul_of_pow_eq hr hζ hx hp he
    have hb' : b (scalar a.val * x) = b x := by
      have hh := hasCharacterValue_mul_left_of_scalar (hb x rfl) (hχ a.val)
      rw [hω a, Units.val_one, one_mul] at hh
      exact (hb _ he).unique hh
    have hratio : kpTwistedStarLiftRatio hn K H c x (scalar a.val * x) = 1 := by
      rw [kpTwistedStarLiftRatio, star_scalar hζ H hH hn hA hr K c hσ x hx hR a.val a.property,
        mul_inv_cancel]
      rfl
    rw [hb', hratio, map_one, Units.val_one, mul_one, kpWeylDiscriminantFactor,
      weylDiscriminant_scalar_mul]
    rfl
  · intro t ht
    apply (hS t).mpr
    by_contra he
    exact ht (by simp only [finsum_eq_if, ite_eq_right he])

set_option maxHeartbeats 800000 in
include hH hA hσ hω hr in
/-- Two lifts from the same representation have the same linear character value
at a regular elliptic element with regular power and nonzero root-sum discriminant. -/
theorem common_value (D : LocalSplitData (projection σ))
    {V W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ (σ).Extension V} {π : Representation ℂ G W} {π' : Representation ℂ G W'}
    (hχ : HasScalarCharacter π scalar ω) (hχ' : HasScalarCharacter π' scalar ω)
    (hl : IsKPCharacterLift hn K H c D ε ρ π) (hl' : IsKPCharacterLift hn K H c D ε ρ π')
    (hπ : IsAdmissible π) (hπ' : IsAdmissible π')
    (x : G) (hx : IsRegularElliptic x) (hp : IsRegularSemisimple (x ^ n))
    (hR : kpRootSumDiscriminant x.val ≠ 0) :
    ∃ b, HasCharacterValue π hπ x b ∧ HasCharacterValue π' hπ' x b := by
  classical
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  obtain ⟨_, _, _, _, _, h⟩ := hl
  obtain ⟨_, _, _, _, _, h'⟩ := hl'
  obtain ⟨a, b, ha, hb, he⟩ := h x hp
  obtain ⟨a', b', ha', hb', he'⟩ := h' x hp
  have hfin : {t : G | t ^ n = x ^ n}.Finite := by
    apply (Set.finite_range (fun a : rootsOfUnity n F => scalar a.val * x)).subset
    intro t ht
    obtain ⟨a, ha⟩ := eq_scalar_mul_of_pow_eq hr hζ hx hp ht
    exact ⟨a, ha.symm⟩
  let S := hfin.toFinset
  have hS (t : G) : t ∈ S ↔ t ^ n = x ^ n := hfin.mem_toFinset
  have hcard : S.card ≠ 0 := (Finset.card_pos.mpr ⟨x, (hS x).mpr rfl⟩).ne'
  rw [ha.unique ha', he', sum_eq hζ hn hA hr K H c hH hσ ε ω hω hχ hx hp hR S hS b hb,
    sum_eq hζ hn hA hr K H c hH hσ ε ω hω hχ' hx hp hR S hS b' hb'] at he
  have hd : (kpWeylDiscriminantFactor x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factor_pos hx).ne'
  have hc : (kpCharacterLiftConstant F r n c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (constant_pos hn r c).ne'
  have hbb : b' x = b x := mul_left_cancel₀ hd (mul_left_cancel₀
    (Nat.cast_ne_zero.mpr hcard : (S.card : ℂ) ≠ 0) (mul_left_cancel₀ (inv_ne_zero hc) he))
  exact ⟨b x, hb x rfl, hbb ▸ hb' x rfl⟩

end Langlands.KazhdanPatterson.EllipticStar
