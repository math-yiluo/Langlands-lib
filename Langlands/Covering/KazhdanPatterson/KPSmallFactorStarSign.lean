import Langlands.Covering.KazhdanPatterson.KPWeylUnitStarSign
import Langlands.Covering.KazhdanPatterson.KPSplitTorsionStarSign
import Langlands.Covering.KazhdanPatterson.KPStarSignRingEquiv
import Langlands.Group.GL.RankOneDeterminant
import Langlands.BaseChange.ScalarCoordinateLevi

/-! # The factor sign comparison in ranks at most three -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar determinant BlockShape)
open GeneralLinearGroup (integralSubgroup)
open Filter ValuativeRel BaseChange _root_.Matrix _root_.Polynomial LocalField CharZeroLocalField
open JacquetLanglands
open scoped _root_.Topology
open private factor_residueChar from Langlands.Covering.KazhdanPatterson.KPIntegralFactorAssembly
open private realize_block_coordinates levi_mulVec block_conjugate from Langlands.BaseChange.ScalarCoordinateLevi

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} {ι : Type} [Fintype ι] {L : ι → Type} [∀ i, Field (L i)]
    [∀ i, Algebra F (L i)] [∀ i, FiniteDimensional F (L i)] {d : ι → ℕ}

private theorem rank_one_weyl {b : ℕ} (h : b = 1) (g : GeneralLinear b F) :
    kpWeylDiscriminantFactor g = 1 := by
  subst b
  conv_lhs => rw [← RankinSelberg.scalar_determinant_rankOne g, ← diagonalUnits_const_eq_scalar,
    kpWeylDiscriminantFactor, weylDiscriminant_diagonalUnits]
  have he : (Finset.univ : Finset (Fin 1)).offDiag = ∅ := by decide
  rw [he, Finset.prod_empty, map_one, Real.sqrt_one]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem sizes_or_degrees (e : (Fin r → F) ≃ₗ[F] ∀ i, Fin (d i) → L i)
    (hr : r ≤ 3) (hd : ∀ i, 0 < d i) : (∀ i, d i = 1) ∨ ∀ i, Module.finrank F (L i) = 1 := by
  classical
  let w (i) := d i * Module.finrank F (L i)
  have hw : ∑ i, w i = r := by
    have h := e.finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_pi_fintype] at h
    simpa [Module.finrank_pi_fintype, w] using h.symm
  by_cases h : ∀ i, d i = 1
  · exact Or.inl h
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hi' : 2 ≤ d i := by have := hd i; omega
  right
  intro j
  have hj : 0 < Module.finrank F (L j) := Module.finrank_pos
  by_contra hn
  have hj' : 2 ≤ Module.finrank F (L j) := by omega
  apply (show ¬ 4 ≤ r by omega)
  rw [← hw]
  by_cases hij : i = j
  · subst j
    exact (Nat.mul_le_mul hi' hj').trans (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _))
  · have hh := Finset.sum_le_sum_of_subset (f := w) (Finset.subset_univ {i,j})
    rw [Finset.sum_pair hij] at hh
    exact le_trans (Nat.add_le_add (hi'.trans (Nat.le_mul_of_pos_right _ Module.finrank_pos))
      (hj'.trans (Nat.le_mul_of_pos_left _ (hd j)))) hh

private theorem integral_conj_power {g : GeneralLinear (r + 1) F}
    (hg : g ∈ integralSubgroup (Fin (r + 1)) 𝒪[F]) (a : GeneralLinear (r + 1) F) :
    ∃ k : ℕ, 0 < k ∧ (a * g * a⁻¹) ^ k ∈ TwistedVanDijk.integralGL F (r + 1) := by
  obtain ⟨s, _, u, _, hj⟩ := exists_integral_topologicalJordanDecomposition g hg
  obtain ⟨m, hm, _, hs⟩ := hj.2.2.1
  have hc : Continuous (fun t : GeneralLinear (r + 1) F => a * t ^ m * a⁻¹) := by fun_prop
  have hlim := (hc.tendsto 1).comp hj.2.2.2
  simp only [Function.comp_def, one_pow, mul_one, mul_inv_cancel] at hlim
  obtain ⟨j, h⟩ := (hlim.eventually ((TwistedVanDijk.isOpen_integralGL _).mem_nhds
    (Subgroup.one_mem _))).exists
  refine ⟨m * residueChar F ^ j, Nat.mul_pos hm (pow_pos (residueChar_prime F).pos _), ?_⟩
  rw [conj_pow, pow_mul, hj.1, hj.2.1.mul_pow, hs, one_mul, ← pow_mul, Nat.mul_comm, pow_mul]
  exact h

variable [CharZero F] [∀ i, ValuativeRel (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsNonarchimedeanLocalField (L i)] [∀ i, (valuation F).HasExtension (valuation (L i))]
  [∀ i, CharZero (L i)]

omit [∀ i, CharZero (L i)] in
set_option maxHeartbeats 600000 in
private theorem rank_one_coordinates [NeZero n]
    (e : (Fin r → F) ≃ₗ[F] ∀ i, Fin (d i) → L i) (hd : ∀ i, d i = 1)
    (g : GeneralLinear r F) (hr : IsRegularSemisimple (g ^ n)) (x : ∀ i, (L i)ˣ)
    (G S U : ∀ i, GeneralLinear (d i) (L i))
    (hx : Function.Surjective (aeval (fun i => (x i : L i)) : F[X] →ₐ[F] (∀ i, L i)))
    (hG : ∀ v i, e (g.val *ᵥ v) i = (G i).val *ᵥ e v i)
    (hj : ∀ i, IsTopologicalJordanDecomposition (residueChar (L i)) (G i) (S i) (U i))
    (hs : ∀ i, (S i).val ^ n = algebraMap (L i) _ (x i)) :
    kpWeylDiscriminantFactor (g ^ n) = 1 := by
  have hj' (i) : IsTopologicalJordanDecomposition (residueChar F) (G i ^ n) (scalar (x i)) (U i ^ n) := by
    rw [← factor_residueChar F (L i), ← show S i ^ n = scalar (x i) from
      Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hs i)]
    exact (hj i).pow n
  choose a ha hpa hsa using fun i => (hj' i).2.2.1
  let m := ∏ i, a i
  have hm : 0 < m := Finset.prod_pos fun i _ => ha i
  have hpm : (residueChar F).Coprime m := Nat.Coprime.prod_right fun i _ => hpa i
  have hs' (i) : (scalar (x i) : GeneralLinear (d i) (L i)) ^ m = 1 := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    rw [show m = a i * k from hk, pow_mul, hsa, one_pow]
  have hxm (i) : x i ^ m = 1 := by
    have h := congrArg determinant (hs' i)
    rw [map_pow, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, hd, pow_one, map_one] at h
    exact h
  have hv := valuation_natCast_eq_one F ((residueChar_prime F).coprime_iff_not_dvd.mp hpm)
  have hp := (residueChar_prime F).pos
  rw [(kpTorsionCoordinateWeyl_pair e g G x hr hG hx hv hxm
    (fun j => residueChar F ^ (m.totient * j)) (fun _ => pow_pos hp _)
    (fun i => (hj' i).tendsto_part hp hm hpm (hs' i))).1]
  exact Finset.prod_eq_one fun i _ => rank_one_weyl (hd i) _

omit [∀ i, (valuation F).HasExtension (valuation (L i))] in
set_option maxHeartbeats 800000 in
private theorem degree_one_coordinates (he : Even n) (h₂ : valuation F (2 : F) = 1)
    (e : (Fin (r + 1) → F) ≃ₗ[F] ∀ i, Fin (d i) → L i) (hd : ∀ i, 0 < d i)
    (hdeg : ∀ i, Module.finrank F (L i) = 1)
    (g : GeneralLinear (r + 1) F) (hg : g ∈ integralSubgroup (Fin (r + 1)) 𝒪[F])
    (hr : IsRegularSemisimple (g ^ n)) (G : ∀ i, GeneralLinear (d i) (L i))
    (hG : ∀ v i, e (g.val *ᵥ v) i = (G i).val *ᵥ e v i) :
    kpStarSign g = ∏ i, kpStarSign (G i) := by
  classical
  let t := (Fintype.equivFin ι).symm
  let B : BlockShape (r + 1) := {
    length := Fintype.card ι
    size := fun j => d (t j)
    positive := fun _ => hd _
    sum_eq := by
      rw [Equiv.sum_comp t d]
      have h := e.finrank_eq
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_pi_fintype] at h
      simpa [Module.finrank_pi_fintype, hdeg] using h.symm }
  let σ (i) : L i ≃ₐ[F] F := (AlgEquiv.ofBijective (Algebra.ofId F (L i))
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (hdeg i))).symm
  let q (j : Fin B.length) : (Fin (r + 1) → F) →ₗ[F] (Fin (B.size j) → F) :=
    LinearMap.pi fun k => (σ (t j)).toLinearMap.comp ((LinearMap.proj k).comp
      ((LinearMap.proj (t j)).comp e.toLinearMap))
  have hq (v w) (h : ∀ j, q j v = q j w) : v = w := by
    apply e.injective
    funext i k
    obtain ⟨j, rfl⟩ := t.surjective i
    exact (σ (t j)).injective (congrFun (h j) k)
  obtain ⟨a, ha⟩ := realize_block_coordinates B q hq
  change ∀ v i j, (a.val *ᵥ v) (B.index i j) = σ (t i) (e v (t i) j) at ha
  let z : B.Levi F := fun j => generalLinearRingEquiv (σ (t j)).toRingEquiv (G (t j))
  have hz : a * g * a⁻¹ = B.leviEmbedding F z := by
    apply block_conjugate B
    intro v i j
    rw [ha, hG, levi_mulVec]
    simp_rw [ha]
    exact RingHom.map_mulVec (σ (t i)).toRingHom _ _ _
  obtain ⟨k, hk, hkg⟩ := integral_conj_power hg a
  rw [hz] at hkg
  have hr' := (isRegularSemisimple_conj_iff a⁻¹ _).mpr hr
  rw [inv_inv, ← conj_pow, hz] at hr'
  rw [← kpStarSign_conj a⁻¹ g, inv_inv, hz, kpStarSign_levi_of_unit B z h₂ he hr'
    (kpLeviDeterminants_unit B z hk hkg), ← Equiv.prod_comp t (fun i => kpStarSign (G i))]
  exact Finset.prod_congr rfl fun j _ => kpStarSign_ringEquiv _ _ (σ (t j)).toRingEquiv _ _

/-- The factor sign comparison for even degree in positive ranks at most three. -/
def KPSmallFactorStarSign (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r n : ℕ) [NeZero n] : Prop :=
  r + 1 ≤ 3 → Even n → n.Coprime (residueChar F) → valuation F (2 : F) = 1 →
    KPFactorStarSign F (r + 1) n

set_option maxHeartbeats 800000 in
theorem kpSmallFactorStarSign [NeZero n] : KPSmallFactorStarSign F r n := by
  classical
  intro hr he hp h₂ g hg hreg ι _ L _ _ _ _ _ _ _ _ d hd x e G S U hx hG hj hs
  rcases sizes_or_degrees e hr hd with h | h
  · have hw := rank_one_coordinates e h g hreg x G S U hx hG hj hs
    rw [kpWeylUnitStarSign he h₂ g hg hreg hw]
    symm
    apply Finset.prod_eq_one
    intro i _
    have hsp : (S i).val.charpoly.Splits := Splits.of_natDegree_le_one (by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, h])
    simp [kpFactorSign, hsp]
  rw [degree_one_coordinates he h₂ e hd h g hg hreg G hG]
  apply Finset.prod_congr rfl
  intro i _
  unfold kpFactorSign
  split_ifs with hsp
  · have hGn (k : ℕ) (v) (j) : e ((g ^ k).val *ᵥ v) j = (G j ^ k).val *ᵥ e v j := by
      induction k generalizing v with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Units.val_mul, ← mulVec_mulVec, ih, hG, pow_succ,
          Units.val_mul, ← mulVec_mulVec]
    have hrG : IsRegularSemisimple (G i ^ n) :=
      regularSemisimple_scalarCoordinate e (g ^ n) (fun j => G j ^ n) (hGn n) hreg i
    have hpL : n.Coprime (residueChar (L i)) := by rw [factor_residueChar F]; exact hp
    have hv : valuation (L i) (2 : L i) = 1 := by
      apply le_antisymm (by simpa using valuation_natCast_le_one (L i) 2) (not_lt.mp ?_)
      rw [← map_ofNat (algebraMap F (L i)), Valuation.HasExtension.val_map_lt_one_iff
        (valuation F) (valuation (L i)), h₂]
      exact lt_irrefl _
    have hsign (b : ℕ) (hb : 0 < b) (g s u : GeneralLinear b (L i))
        (hj' : IsTopologicalJordanDecomposition (residueChar (L i)) g s u)
        (hsp' : s.val.charpoly.Splits) (hs' : s.val ^ n = algebraMap (L i) _ (x i))
        (hr' : IsRegularSemisimple (g ^ n)) : kpStarSign g = 1 := by
      cases b with
      | zero => omega
      | succ b => exact kpSplitTorsionStarSign he hpL hv g s u (x i) hj' hsp' hs' hr'
    exact hsign _ (hd i) _ _ _ (hj i) hsp (hs i) hrG
  · rfl

end Langlands.KazhdanPatterson
