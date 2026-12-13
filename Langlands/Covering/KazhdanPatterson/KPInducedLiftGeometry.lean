import Langlands.BaseChange.LeviClassSystem
import Langlands.BaseChange.WeylTorusConjugatorHeight
import Langlands.BaseChange.GeneralLinearLeviDiscriminant
import Langlands.BaseChange.RelativeParabolicDiscriminantRegular
import Langlands.BaseChange.InducedCharacterFormulaStatement
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralConjugation

/-! # Power fibres in the induced character formula -/

noncomputable section

namespace Langlands.KazhdanPatterson.InducedLift

open GeneralLinear (BlockShape)
open BaseChange JacquetLanglands

variable {F : Type} [Field F] {r n k : ℕ}

/-- The roots of a regular semisimple element are finite in number and themselves regular
semisimple. All are diagonal in the same basis over the algebraic closure. -/
theorem power_fibre [NeZero n] {a : GeneralLinear r F} (ha : IsRegularSemisimple a) :
    Finite {t : GeneralLinear r F // t ^ n = a} ∧
      ∀ t : GeneralLinear r F, t ^ n = a → IsRegularSemisimple t := by
  classical
  let E := AlgebraicClosure F
  let φ : GeneralLinear r F →* GeneralLinear r E :=
    Matrix.GeneralLinearGroup.map (algebraMap F E)
  have hsep : (φ a).val.charpoly.Separable := by
    change (a.val.map (algebraMap F E)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact ha.map
  obtain ⟨w, d, hd, hw⟩ := WeylTorus.exists_mul_eq_diagonal_mul _ hsep (IsAlgClosed.splits _)
  let b := fun t => w * φ t * w⁻¹
  have diag (t : GeneralLinear r F) (ht : t ^ n = a) :
      (b t).val = Matrix.diagonal (b t).val.diag ∧ ∀ i, (b t).val.diag i ^ n = d i := by
    have hbpow : ((b t) ^ n).val = Matrix.diagonal d := by
      rw [show (b t) ^ n = w * φ a * w⁻¹ by
        rw [← ht, map_pow φ]
        exact conj_pow (a := w) (b := φ t) (i := n)]
      change w.val * (φ a).val * w⁻¹.val = Matrix.diagonal d
      rw [hw, mul_assoc, Units.mul_inv, mul_one]
    have hcomm : (b t).val * Matrix.diagonal d = Matrix.diagonal d * (b t).val := by
      rw [← hbpow]
      exact congrArg Units.val ((Commute.refl (b t)).pow_right n).eq
    have hdiag := WeylTorus.eq_diagonal_of_commute_diagonal hd hcomm
    refine ⟨hdiag, fun i => ?_⟩
    rw [Units.val_pow_eq_pow_val, hdiag, Matrix.diagonal_pow] at hbpow
    simpa only [Matrix.diagonal_apply_eq, Pi.pow_apply] using congrArg (fun M => M i i) hbpow
  constructor
  · let f : {t : GeneralLinear r F // t ^ n = a} →
        ∀ i, ↥(Polynomial.nthRoots n (d i)).toFinset := fun t i =>
      ⟨(b t.val).val.diag i, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_nthRoots (NeZero.pos n)).mpr ((diag t.val t.property).2 i))⟩
    apply Finite.of_injective f
    intro t u heq
    have hb : b t.val = b u.val := by
      apply Units.ext
      exact (diag _ t.property).1.trans ((congrArg Matrix.diagonal (funext fun i =>
        congrArg Subtype.val (congrFun heq i))).trans (diag _ u.property).1.symm)
    have hp : φ t.val = φ u.val := mul_left_cancel (mul_right_cancel hb)
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact (algebraMap F E).injective (congrArg (fun v => v.val i j) hp)
  · intro t ht
    have hdi : Function.Injective (b t).val.diag := by
      intro i j hij
      apply hd
      rw [← (diag t ht).2 i, ← (diag t ht).2 j, hij]
    have hs : (b t).val.charpoly.Separable := by
      rw [(diag t ht).1, Matrix.charpoly_diagonal]
      exact Polynomial.separable_prod_X_sub_C_iff.mpr hdi
    rw [show b t = (w⁻¹)⁻¹ * φ t * w⁻¹ by rw [inv_inv], charpoly_conj] at hs
    change (t.val.map (algebraMap F E)).charpoly.Separable at hs
    rw [Matrix.charpoly_map, Polynomial.separable_map] at hs
    exact hs

variable (B : BlockShape r) {a : GeneralLinear r F} {m : B.Levi F}

theorem pow_conjugate {G : Type*} [Group G] (g t : G) (l : ℕ) :
    (g⁻¹ * t * g) ^ l = g⁻¹ * t ^ l * g :=
  map_pow (MulAut.conj g)⁻¹ t l |>.symm

/-- A fixed conjugator carrying the power into the Levi identifies the whole fibre with the
product of the power fibres in the blocks. -/
theorem fibreEquiv (ha : IsRegularSemisimple a) (g : GeneralLinear r F)
    (hg : g⁻¹ * a * g = B.leviEmbedding F m) :
    ∃ e : {t : GeneralLinear r F // t ^ n = a} ≃
      (∀ i, {u : GeneralLinear (B.size i) F // u ^ n = m i}),
      ∀ t : {t : GeneralLinear r F // t ^ n = a}, g⁻¹ * t.val * g = B.leviEmbedding F (fun i => (e t i).val) := by
  classical
  have hm : IsRegularSemisimple (B.leviEmbedding F m) := hg ▸ isRegularSemisimple_conj ha g
  have hl (t : {t : GeneralLinear r F // t ^ n = a}) :
      ∃ u, B.leviEmbedding F u = g⁻¹ * t.val * g := by
    apply mem_leviSubgroup_of_commute_regular B hm
    rw [← show (g⁻¹ * t.val * g) ^ n = B.leviEmbedding F m by
      rw [pow_conjugate, t.property, hg]]
    exact (Commute.refl _).pow_right _
  choose v hv using hl
  have hpow (t) : (v t) ^ n = m := by
    apply B.leviEmbedding_injective F
    rw [map_pow, hv, pow_conjugate, t.property, hg]
  refine ⟨⟨fun t i => ⟨v t i, by simpa only [Pi.pow_apply] using congrFun (hpow t) i⟩,
    fun u => ⟨g * B.leviEmbedding F (fun i => (u i).val) * g⁻¹, ?_⟩, ?_, ?_⟩, fun t => (hv t).symm⟩
  · rw [conj_pow, ← map_pow, show (fun i => (u i).val) ^ n = m by
      funext i; exact (u i).property, ← hg]
    group
  · intro t
    apply Subtype.ext
    change g * B.leviEmbedding F (v t) * g⁻¹ = t.val
    rw [hv]
    group
  · intro u
    funext i
    apply Subtype.ext
    apply congrFun (f := v _) (g := fun j => (u j).val) _ i
    apply B.leviEmbedding_injective F
    rw [hv]
    dsimp
    group

/-- The same conjugators that give a system for a regular power give one for each root,
by applying the fibre equivalences. -/
theorem root_classes {M : Fin k → B.Levi F} (ha : IsRegularSemisimple a)
    (hM : IsLeviClassSystem B a M) (g : Fin k → GeneralLinear r F)
    (hg : ∀ j, (g j)⁻¹ * a * g j = B.leviEmbedding F (M j))
    {t : GeneralLinear r F} (ht : t ^ n = a) (u : Fin k → B.Levi F)
    (hu : ∀ j, (g j)⁻¹ * t * g j = B.leviEmbedding F (u j)) :
    IsLeviClassSystem B t u := by
  have hp (j) : (u j) ^ n = M j := by
    apply B.leviEmbedding_injective F
    rw [map_pow, ← hu, pow_conjugate, ht, hg]
  refine ⟨fun j => ⟨g j, hu j⟩, ?_, ?_⟩
  · rintro j l ⟨y, hy⟩
    apply hM.2.1 j l
    exact ⟨y, by rw [← hp, ← hp l, ← pow_conjugate, hy]⟩
  · rintro v ⟨x, hx⟩
    have hx' : x⁻¹ * a * x = B.leviEmbedding F (v ^ n) := by
      rw [← ht, ← pow_conjugate, hx, map_pow]
    obtain ⟨j, y, hy⟩ := hM.2.2 _ ⟨x, hx'⟩
    let b := g j * B.leviEmbedding F y
    have hb : b⁻¹ * a * b = B.leviEmbedding F (v ^ n) := by
      rw [← hy, map_mul, map_mul, map_inv, ← hg]
      dsimp [b]
      group
    have hc : Commute (b⁻¹ * x) (B.leviEmbedding F (v ^ n)) := by
      show _ * _ = _ * _
      calc
        _ = b⁻¹ * a * x := by rw [← hx']; group
        _ = _ := by rw [← hb]; group
    have hr : IsRegularSemisimple (B.leviEmbedding F (v ^ n)) :=
      hx' ▸ isRegularSemisimple_conj ha x
    obtain ⟨z, hz⟩ := mem_leviSubgroup_of_commute_regular B hr hc
    refine ⟨j, y * z, B.leviEmbedding_injective F ?_⟩
    rw [map_mul, map_mul, map_inv, map_mul, hz, ← hu, ← hx]
    dsimp [b]
    group

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The inducing weight cancels the off-block part of the discriminant. -/
theorem weight (ha : IsRegularSemisimple a) (g : GeneralLinear r F)
    (hg : g⁻¹ * a * g = B.leviEmbedding F m) :
    (kpWeylDiscriminantFactor a : ℂ) * relativeDiscriminantWeight B m =
      ∏ i, (kpWeylDiscriminantFactor (m i) : ℂ) := by
  have hm : IsRegularSemisimple (B.leviEmbedding F m) := hg ▸ isRegularSemisimple_conj ha g
  let ν := LocalField.residueNormalizedAbsoluteValue F
  have hpos : 0 < Real.sqrt (ν (relativeParabolicDiscriminant B F m)) :=
    Real.sqrt_pos.mpr (ν.pos (relativeParabolicDiscriminant_ne_zero B hm))
  rw [← kpWeylDiscriminantFactor_conj g a, hg, ← Complex.ofReal_prod]
  unfold relativeDiscriminantWeight kpWeylDiscriminantFactor
  rw [← Complex.ofReal_mul, weylDiscriminant_leviEmbedding B m (isRegularSemisimple_block B hm),
    map_mul, map_prod, Real.sqrt_mul' _ (ν.nonneg _),
    Real.sqrt_prod _ (fun _ _ => ν.nonneg _), mul_inv_cancel_right₀ hpos.ne']

variable [CharZero F] [NeZero n]

private theorem degree_ne_zero (s : ℕ) (c : ℤ) :
    kpLocalDegreeFactor F (kpCenterDegree s n c) ≠ 0 := by
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hd : kpCenterDegree s n c ≠ 0 := by
    unfold kpCenterDegree
    exact fun h => hn (Int.gcd_eq_zero_iff.mp h).1
  have hf : (kpCenterDegree s n c : F) ≠ 0 := by exact_mod_cast hd
  exact mul_ne_zero (by exact_mod_cast hd)
    (Real.rpow_pos_of_pos ((LocalField.residueNormalizedAbsoluteValue F).pos hf) _).ne'

/-- The factor on the restricted tensor product converts the product of the inverse
normalizations into the ambient inverse normalization. -/
theorem normalization (c : ℤ) :
    (((∏ i, kpLocalDegreeFactor F (kpCenterDegree (B.size i) n c)) /
      kpLocalDegreeFactor F (kpCenterDegree r n c) : ℝ) : ℂ) *
      (∏ i, ((kpCharacterLiftConstant F (B.size i) n c)⁻¹ : ℂ)) =
        ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ) := by
  let ν := LocalField.residueNormalizedAbsoluteValue F
  have hn : (n : F) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hd : (∏ i, kpLocalDegreeFactor F (kpCenterDegree (B.size i) n c)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => degree_ne_zero _ _
  have hp : (∏ i, ν (n : F) ^ ((B.size i : ℝ) / 2)) = ν (n : F) ^ ((r : ℝ) / 2) := by
    rw [← Real.rpow_sum_of_pos (ν.pos hn), ← Finset.sum_div, ← Nat.cast_sum, B.sum_eq]
  dsimp only [ν] at hp
  simp only [kpCharacterLiftConstant, Finset.prod_inv_distrib, ← Complex.ofReal_prod,
    Finset.prod_mul_distrib, hp, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  rw [div_eq_mul_inv, mul_inv, mul_inv]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ hd, one_mul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] [NeZero n] in
/-- A conditional finite sum over roots is a sum indexed by the fibre. -/
theorem root_sum (f : GeneralLinear r F → ℂ) [Fintype {t : GeneralLinear r F // t ^ n = a}] :
    (∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = a), f t) =
    ∑ t : {t : GeneralLinear r F // t ^ n = a}, f t.val := by
  rw [← finsum_subtype_eq_finsum_cond (f := f), finsum_eq_sum_of_fintype]

/-- Multiplication of the block formulas and the exchange of the two finite summations.
`f` includes the block discriminant, linear character and coefficient character. -/
theorem assemble_sum (c : ℤ) {T : Type} [Fintype T]
    {U : Fin k → Fin B.length → Type} [∀ j i, Fintype (U j i)]
    (e : ∀ j, T ≃ (∀ i, U j i)) (f : ∀ j i, U j i → ℂ)
    (A : Fin k → Fin B.length → ℂ) (D : T → ℂ)
    (hA : ∀ j i, A j i = ((kpCharacterLiftConstant F (B.size i) n c)⁻¹ : ℂ) *
      ∑ u, f j i u)
    (hD : ∀ t, D t = ∑ j, ∏ i, f j i (e j t i)) :
    (∑ j, (((∏ i, kpLocalDegreeFactor F (kpCenterDegree (B.size i) n c)) /
      kpLocalDegreeFactor F (kpCenterDegree r n c) : ℝ) : ℂ) * ∏ i, A j i) =
        ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ) * ∑ t, D t := by
  classical
  simp_rw [hD]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [hA]
  rw [Finset.prod_mul_distrib, ← mul_assoc, normalization, Fintype.prod_sum]
  exact congrArg (_ * ·) (Equiv.sum_comp (e j) (fun u => ∏ i, f j i (u i))).symm

end Langlands.KazhdanPatterson.InducedLift
