import Langlands.Covering.KazhdanPatterson.KPFixedCentreCoverRay
import Langlands.Covering.KazhdanPatterson.KPSplitHeckeIntegralGeometry
import Langlands.Representation.Jacquet.ContractingDoubleCoset
import Langlands.Group.GL.StrictPrincipalContraction
import Langlands.Group.GL.LeviCongruenceSubgroup
import Langlands.Group.GL.UpperCorrectionHaar
import Langlands.Group.GL.DiagonalLevi
import Langlands.BaseChange.LeviClassSystem

/-! # Split regular support on a contracting ray -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa Jacquet JacquetLanglands
open Conductor Conductor.SphericalCyclicity MeasureTheory BaseChange
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r : ℕ}
local notation "v" => ValuativeRel.valuation F
local notation "G" => GeneralLinear (r + 1) F
local notation "J" => principalLevelSubgroup F r
local notation "B" => singletons (r + 1)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem ratio_bound {π : Fˣ} (hp : IsUniformizingElement v π)
    {x y : Fˣ} (hlt : v (x : F) < v (y : F)) :
    v ((x * y⁻¹ : Fˣ) : F) ≤ v (π : F) := by
  have h : v ((x * y⁻¹ : Fˣ) : F) < 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, ← div_eq_mul_inv]
    exact (div_lt_one₀ (valuation_pos v y)).mpr hlt
  obtain ⟨m, hm⟩ := hp.2 _ (x * y⁻¹).ne_zero
  have hanti := zpow_right_strictAnti₀ (valuation_pos v π) hp.1
  rw [hm] at h ⊢
  have hmpos : (0 : ℤ) < m := hanti.lt_iff_gt.mp (by simpa using h)
  exact (hanti.antitone (show (1 : ℤ) ≤ m by omega)).trans_eq (zpow_one _)

/-- Principal levels starting at any positive depth give a strict Iwahori
filtration for a block scalar with strictly increasing valuations. -/
def kpPrincipalRayFiltration (D : BlockShape (r + 1)) (a : Fin D.length → Fˣ)
    (ha : StrictMono (fun i => v (a i : F))) (d : ℕ) (hd : 0 < d) :
    StrictIwahoriFiltration (J d) (D.unipotentSubgroup F) (D.leviSubgroup F)
      (D.oppositeUnipotentSubgroup F) (D.blockScalar F a) (MulEquiv.refl G) := by
  have hp := (exists_isUniformizingElement F).choose_spec
  have hratio := fun i j (h : i < j) => ratio_bound hp (x := a i) (y := a j) (ha h)
  refine { level := fun j => J (d+j)
           level_zero := rfl
           level_le := fun j => principalLevelSubgroup_antitone F r (Nat.le_add_right d j)
           normalizes := fun j => (principalLevelSubgroup_antitone F r (Nat.zero_le d)).trans
             (integral_le_normalizer_principalLevel F (d+j))
           stable := fun _ _ => Iff.rfl
           cofinal := ?_
           factor := fun j _ hg => D.exists_principalLevel_factor F (d+j) (by omega) hg
           upper := fun _ _ hg => D.upper_conj_mem_principalLevel_succ hp a hratio hg
           lower := fun _ _ hg => D.lower_inv_conj_mem_principalLevel_succ hp a hratio hg }
  intro U hU
  obtain ⟨j, _, hj⟩ := exists_pos_principalLevelOpenSubgroup_subset F r hU
  exact ⟨j, fun _ hg => hj (principalLevelSubgroup_antitone F r (Nat.le_add_left _ _) hg)⟩

/-- Every element in the principal double coset is conjugate by a principal
unit to a diagonal with the same valuations as the original diagonal. -/
theorem kp_exists_diagonal_of_mem_principal_ray (a : Fin (r + 1) → Fˣ)
    (ha : StrictMono (fun i => v (a i : F))) {d : ℕ} (hd : 0 < d) {x : G}
    (hx : x ∈ DoubleCoset.doubleCoset ((B).blockScalar F a) (J d : Set G) (J d : Set G)) :
    ∃ i ∈ J d, ∃ b : Fin (r+1) → Fˣ, diagonalUnits (a⁻¹ * b) ∈ J d ∧
      (∀ j, v (b j : F) = v (a j : F)) ∧
      i⁻¹ * diagonalUnits b * i = x := by
  let H := kpPrincipalRayFiltration B a ha d hd
  have hJ : IsCompact (J d : Set G) := isCompact_principalLevelOpenSubgroup F r d
  rw [H.doubleCoset_eq_twistedLeviSaturation ((B).leviSubgroup_le_normalizer_unipotentSubgroup F)
    hJ (hJ.inter_right ((B).isClosed_leviSubgroup F)) continuous_id] at hx
  obtain ⟨i, hi, m, hm, rfl⟩ := hx
  obtain ⟨b, hb⟩ := exists_diagonal_of_mem_singletons_leviSubgroup F hm.2
  have he : m = diagonalUnits b := Units.ext (by rw [diagonalUnits_val]; exact hb)
  have he' : (B).blockScalar F a = diagonalUnits a := by
    apply Units.ext
    ext j k
    rw [singletons_blockScalar_apply, diagonalUnits_val, Matrix.diagonal_apply]
  refine ⟨i, hi, a * b, ?_, ?_, ?_⟩
  · rw [inv_mul_cancel_left, ← he]
    exact hm.1
  · intro j
    obtain ⟨π, hp⟩ := exists_isUniformizingElement F
    have hb' := ((mem_principalLevelSubgroup_iff hp m).mp
      (principalLevelSubgroup_antitone F r hd hm.1)).1 j j
    simp only [hb, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, pow_one] at hb'
    have hb1 : v (b j : F) = 1 := by
      exact ((v).map_eq_of_sub_lt ((hb'.trans_lt hp.1).trans_eq (map_one v).symm)).trans (map_one v)
    rw [Pi.mul_apply, Units.val_mul, map_mul, hb1, mul_one]
  · rw [he, he', map_mul, ← mul_assoc]
    rfl

open Hecke.TestFunction

variable {n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
  [T2Space σ.Extension]
  [MeasurableSpace σ.Extension]
  (μ : Measure σ.Extension) (K : OpenSubgroup σ.Extension)
  (hK : IsCompact (K : Set σ.Extension))

local notation "t" => coverBlockScalarPower (singletons (r+1)) σ n (kpRayScalar (singletons (r+1)))

/-- The projection of a point in the support of the normalized test has
a diagonal representative in the expected principal translate. -/
theorem kpContractingTest_diagonal (hn : (n : F) ≠ 0) {d : ℕ} (hd : 0 < d)
    (hl : ∀ x ∈ K, projection σ x ∈ J d) {k : ℕ} (hk : 0 < k) {x : σ.Extension}
    (hx : kpContractingTest μ K hK t k x ≠ 0) :
    let a : Fin (r+1) → Fˣ := (kpRayScalar B ^ n) ^ k
    ∃ i ∈ J d, ∃ b : Fin (r+1) → Fˣ, diagonalUnits (a⁻¹ * b) ∈ J d ∧
      (∀ j, v (b j : F) = v (a j : F)) ∧ StrictMono (fun j => v (b j : F)) ∧
      i⁻¹ * diagonalUnits b * i = projection σ x := by
  intro a
  have ha : StrictMono (fun j => v (a j : F)) := by
    intro j l hjl
    have hs := strictMono_kpRayScalar hn B hjl
    simp only [a, Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow] at hs ⊢
    exact pow_lt_pow_left₀ hs zero_le hk.ne'
  have hx' : x ∈ doubleCosetSet K ((t) ^ k) := by
    rw [← support_doubleCosetIndicator K hK]
    intro hzero
    apply hx
    unfold kpContractingTest
    change (_ : ℂ) • (doubleCosetIndicator K hK ((t) ^ k) x) = 0
    rw [hzero, smul_zero]
  have ht : projection σ ((t) ^ k) = (B).blockScalar F a := by
    rw [map_pow, coverBlockScalarPower, map_pow]
    change (((B).blockScalar F (kpRayScalar B)) ^ n) ^ k = _
    rw [← map_pow, ← map_pow]
  have hmem : projection σ x ∈ DoubleCoset.doubleCoset ((B).blockScalar F a) (J d : Set G) (J d : Set G) := by
    obtain ⟨u, hu, w, hw, rfl⟩ := (mem_doubleCosetSet _ _ _).mp hx'
    rw [DoubleCoset.mem_doubleCoset]
    exact ⟨_, hl u hu, _, hl w hw, by rw [map_mul, map_mul, ht]⟩
  obtain ⟨i, hi, b, hb, hv, he⟩ := kp_exists_diagonal_of_mem_principal_ray a ha hd hmem
  exact ⟨i, hi, b, hb, hv, fun j l hjl => by simpa only [hv] using ha hjl, he⟩

/-- In particular, the projected support is regular semisimple at every
positive power, at any level projecting into the first principal subgroup. -/
theorem kpContractingTest_regular (hn : (n : F) ≠ 0) (hl : ∀ x ∈ K, projection σ x ∈ J 1)
    {k : ℕ} (hk : 0 < k) {x : σ.Extension} (hx : kpContractingTest μ K hK t k x ≠ 0) :
    IsRegularSemisimple (projection σ x) := by
  obtain ⟨i, _, b, _, _, hs, he⟩ := kpContractingTest_diagonal σ μ K hK hn Nat.one_pos hl hk hx
  rw [← he]
  exact isRegularSemisimple_conj ((kp_isRegularSemisimple_diagonalUnits_iff b).mpr
    (fun j l h => hs.injective (by exact congrArg (fun u : Fˣ => v (u : F)) h))) i

end Langlands.KazhdanPatterson
