import Langlands.Covering.KazhdanPatterson.KPContractingBlockGeometryStatement
import Langlands.BaseChange.KappaJacquetChamberWeyl
import Langlands.BaseChange.GeneralLinearConjugationInduction
import Langlands.BaseChange.LeviClassSystem
import Langlands.BaseChange.WeylTorusConjugatorHeight
import Langlands.LocalField.FiniteExtension

/-! # Power fibres and Weyl factors under block scalar translation -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange GeneralLinear GeneralLinear.Iwasawa Jacquet JacquetLanglands
  LocalField _root_.Polynomial Filter ValuativeRel
open scoped NNReal

variable {F E : Type} [Field F] [Field E] {r : ℕ}

private theorem regular_iff_injective (φ : F →+* E) (g : GeneralLinear r F)
    (s : GeneralLinear r E) (d : Fin r → E)
    (hd : (s⁻¹ * Matrix.GeneralLinearGroup.map φ g * s).val = Matrix.diagonal d) :
    IsRegularSemisimple g ↔ Function.Injective d := by
  have h := BaseChange.charpoly_conj s (Matrix.GeneralLinearGroup.map φ g)
  rw [hd, Matrix.charpoly_diagonal] at h
  change g.val.charpoly.Separable ↔ _
  rw [← Polynomial.separable_map φ, ← Matrix.charpoly_map]
  change (Matrix.GeneralLinearGroup.map φ g).val.charpoly.Separable ↔ _
  rw [← h, separable_prod_X_sub_C_iff]

private theorem regular_diagonalization (φ : F →+* E) (g : GeneralLinear r F)
    (hg : IsRegularSemisimple g) (hs : (g.val.charpoly.map φ).Splits) :
    ∃ (s : GeneralLinear r E) (d : Fin r → Eˣ),
      s⁻¹ * Matrix.GeneralLinearGroup.map φ g * s = diagonalUnits d ∧
      Function.Injective (fun i => (d i : E)) := by
  let M := Matrix.GeneralLinearGroup.map φ g
  have hmap : M.val.charpoly = g.val.charpoly.map φ := Matrix.charpoly_map _ _
  have hsep : M.val.charpoly.Separable := hmap.symm ▸ hg.map
  obtain ⟨s, d, hd, _⟩ := exists_conj_diagonal_of_splits M M.val.charpoly
    (Matrix.charpoly_monic _).ne_zero (hmap.symm ▸ hs) (nodup_roots hsep)
    (Matrix.aeval_self_charpoly _)
  refine ⟨s, d, hd, (regular_iff_injective φ g s _ ?_).mp hg⟩
  rw [show s⁻¹ * Matrix.GeneralLinearGroup.map φ g * s = diagonalUnits d from hd,
    diagonalUnits_val]

private theorem regular_power_fibre (n : ℕ) [NeZero n] (g : GeneralLinear r F)
    (hg : IsRegularSemisimple g) : Set.Finite {t : GeneralLinear r F | t ^ n = g} ∧
      ∀ t : GeneralLinear r F, t ^ n = g → IsRegularSemisimple t := by
  classical
  let K := g.val.charpoly.SplittingField
  let φ := algebraMap F K
  obtain ⟨s, a, ha, hinj⟩ := regular_diagonalization φ g hg (SplittingField.splits _)
  let C (t : GeneralLinear r F) := s⁻¹ * Matrix.GeneralLinearGroup.map φ t * s
  let d (t : GeneralLinear r F) := (C t).val.diag
  have hroot (t : GeneralLinear r F) (ht : t ^ n = g) :
      (C t).val = Matrix.diagonal (d t) ∧ (d t) ^ n = fun i => (a i : K) := by
    have hp : (C t) ^ n = diagonalUnits a := by
      have hm := congrArg (Matrix.GeneralLinearGroup.map (n := Fin r) φ) ht
      rw [map_pow] at hm
      rw [← ha, ← hm]
      simpa only [C, inv_inv] using
        (conj_pow (a := s⁻¹) (b := Matrix.GeneralLinearGroup.map φ t) (i := n))
    have hp' := congrArg Units.val hp
    rw [Units.val_pow_eq_pow_val, diagonalUnits_val] at hp'
    have he : (C t).val = Matrix.diagonal (d t) := by
      apply WeylTorus.eq_diagonal_of_commute_diagonal hinj
      rw [← hp']
      exact ((Commute.refl _).pow_right n).eq
    rw [he, Matrix.diagonal_pow] at hp'
    exact ⟨he, Matrix.diagonal_injective hp'⟩
  constructor
  · let S (i : Fin r) := nthRootsFinset n (a i : K)
    let f : {t : GeneralLinear r F | t ^ n = g} → ∀ i, ↥(S i) := fun t i =>
      ⟨d t.val i, (mem_nthRootsFinset (NeZero.pos n) _).mpr
        (congrFun (hroot t.val t.property).2 i)⟩
    apply Set.finite_coe_iff.mp
    apply Finite.of_injective f
    intro t u h
    have hd : d t.val = d u.val := funext fun i => congrArg Subtype.val (congrFun h i)
    have he : C t.val = C u.val := Units.ext (by
      rw [(hroot _ t.property).1, (hroot _ u.property).1, hd])
    have hm := mul_left_cancel (mul_right_cancel he)
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact φ.injective (congrArg (fun x : GeneralLinear r K => x.val i j) hm)
  · intro t ht
    obtain ⟨he, hp⟩ := hroot t ht
    apply (regular_iff_injective φ t s (d t) he).mpr
    intro i j hij
    apply hinj
    rw [← hp, Pi.pow_apply, Pi.pow_apply, hij]

private theorem diagonalize_translate (φ : F →+* E) (x : GeneralLinear r F)
    (s : GeneralLinear r E) (d : Fin r → Eˣ)
    (hd : s⁻¹ * Matrix.GeneralLinearGroup.map φ x * s = diagonalUnits d) (c : Fˣ) :
    s⁻¹ * Matrix.GeneralLinearGroup.map φ (scalar c * x) * s =
      diagonalUnits (fun i => Units.map φ.toMonoidHom c * d i) := by
  have hm : Matrix.GeneralLinearGroup.map φ (scalar (n := r) c) =
      scalar (Units.map φ.toMonoidHom c) := by
    apply Units.ext
    exact Matrix.diagonal_map (d := fun _ : Fin r => (c : F)) (map_zero φ)
  have he : scalar (n := r) (Units.map φ.toMonoidHom c) =
      diagonalUnits (fun _ : Fin r => Units.map φ.toMonoidHom c) := by
    apply Units.ext
    rfl
  rw [map_mul, hm, ← mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute _ s⁻¹,
    mul_assoc, mul_assoc, ← mul_assoc s⁻¹, hd, he, ← map_mul]
  rfl

private theorem eventually_pow_mul_lt {a b c d : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hd : 0 < d) : ∀ᶠ j : ℕ in atTop, a ^ j * c < b ^ j * d := by
  have hb := ha.trans hab
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha.le hb.le)
    ((div_lt_one hb).mpr hab)
  filter_upwards [h.eventually (gt_mem_nhds (div_pos hd hc))] with j hj
  rw [div_pow, div_lt_div_iff₀ (pow_pos hb j) hc] at hj
  exact hj.trans_eq (mul_comm _ _)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem eventually_separated (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    (a b : Fˣ) (hab : residueNormalizedAbsoluteValue F (a : F) <
      residueNormalizedAbsoluteValue F (b : F)) (c d : Kˣ) :
    letI := FiniteExtension.valuativeRel F K
    ∀ᶠ j : ℕ in atTop,
      valuation K (algebraMap F K (a : F) ^ j * (c : K)) <
      valuation K (algebraMap F K (b : F) ^ j * (d : K)) := by
  let := LocalGalois.localNormedField F
  let := FiniteExtension.normedField F K
  let := FiniteExtension.normedAlgebra F K
  let := FiniteExtension.valuativeRel F K
  have h : ‖(a : F)‖ < ‖(b : F)‖ := by
    exact lt_of_not_ge fun h' => hab.not_ge (residueNormalizedAbsoluteValue_le_of_valuation_le
      ((LocalGalois.localNormedField_le F _ _).mp h'))
  filter_upwards [eventually_pow_mul_lt (norm_pos_iff.mpr a.ne_zero) h
    (norm_pos_iff.mpr c.ne_zero) (norm_pos_iff.mpr d.ne_zero)] with j hj
  apply lt_of_not_ge
  rw [← Valuation.vle_iff_le (valuation K)]
  change ¬ ‖algebraMap F K (b : F) ^ j * (d : K)‖ ≤ ‖algebraMap F K (a : F) ^ j * (c : K)‖
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_algebraMap', norm_algebraMap']
  exact hj.not_ge

private theorem weyl_half_modulus (B : BlockShape r) (y : B.Levi F)
    (h : residueAbsoluteNNReal F (weylDiscriminant (B.leviEmbedding F y)) =
      (∏ i, residueAbsoluteNNReal F (weylDiscriminant (y i))) *
        ((LocalFieldData.ofInstances F).leviModulus B y : ℝ≥0)⁻¹) :
    (kpWeylDiscriminantFactor (B.leviEmbedding F y) : ℂ) *
      ((LocalFieldData.ofInstances F).leviHalfModulus B y : ℂ) =
      ∏ i, (kpWeylDiscriminantFactor (y i) : ℂ) := by
  let δ := (LocalFieldData.ofInstances F).leviModulus B y
  have he : NNReal.sqrtHom (residueAbsoluteNNReal F (weylDiscriminant (B.leviEmbedding F y))) *
      NNReal.sqrtHom (δ : ℝ≥0) = ∏ i, NNReal.sqrtHom (residueAbsoluteNNReal F
        (weylDiscriminant (y i))) := by
    rw [← map_mul, h, mul_assoc, inv_mul_cancel₀ δ.ne_zero, mul_one, map_prod]
  have hsqrt (u : ℝ≥0) : NNReal.sqrtHom u = NNReal.sqrt u := rfl
  have hs := congrArg (fun x : ℝ≥0 => (x : ℂ)) he
  simp only [NNReal.coe_mul, NNReal.coe_prod, Complex.ofReal_mul, Complex.ofReal_prod,
    hsqrt, Real.coe_sqrt] at hs
  rw [LocalFieldData.leviHalfModulus_apply, Real.coe_sqrt]
  exact hs

private theorem concat_injective [ValuativeRel E] (B : BlockShape r)
    (d : ∀ i, Fin (B.size i) → Eˣ) (hd : ∀ i, Function.Injective (d i))
    (hlt : ∀ p q : Fin r, B.coordinateBlock p < B.coordinateBlock q →
      valuation E (d (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2 : E) <
      valuation E (d (B.indexEquiv.symm q).1 (B.indexEquiv.symm q).2 : E)) :
    Function.Injective (fun p => (d (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2 : E)) := by
  intro p q he
  have hblock : B.coordinateBlock p = B.coordinateBlock q := by
    rcases lt_trichotomy (B.coordinateBlock p) (B.coordinateBlock q) with h | h | h
    · exact ((hlt p q h).ne (congrArg (valuation E) he)).elim
    · exact h
    · exact ((hlt q p h).ne (congrArg (valuation E) he.symm)).elim
  apply B.indexEquiv.symm.injective
  unfold BlockShape.coordinateBlock at hblock
  dsimp only at he
  generalize B.indexEquiv.symm p = u, B.indexEquiv.symm q = v at he hblock ⊢
  obtain ⟨i, k⟩ := u
  obtain ⟨j, l⟩ := v
  change i = j at hblock
  subst j
  exact congrArg (Sigma.mk i) (hd i (Units.ext he))

/-- Positive power fibres over regular elements and the Weyl factor on sufficiently
separated block scalar translates. -/
theorem kpContractingBlockGeometry : KPContractingBlockGeometryStatement := by
  intro F _ _ _ _ _ n _
  refine ⟨fun _ g hg => regular_power_fibre n g hg, ?_⟩
  intro r B _ a ha x hx z T
  let P := (B.leviEmbedding F x).val.charpoly
  let K := P.SplittingField
  let φ := algebraMap F K
  let := FiniteExtension.valuativeRel F K
  have hs : (P.map φ).Splits := SplittingField.splits _
  have hsplit (i : Fin B.length) : ((x i).val.charpoly.map φ).Splits :=
    hs.of_dvd ((Matrix.charpoly_monic _).map φ).ne_zero
      (Polynomial.map_dvd _ (charpoly_dvd_of_leviEmbedding B x i))
  choose s d hsdiag hinj using fun i => regular_diagonalization φ (x i) (hx i) (hsplit i)
  let e (j : ℕ) (i : Fin B.length) (k : Fin (B.size i)) :=
    Units.map φ.toMonoidHom (a i ^ j) * d i k
  let D (j : ℕ) (p : Fin r) := e j (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2
  have hsep : ∀ᶠ j : ℕ in atTop, ∀ p q, B.coordinateBlock p < B.coordinateBlock q →
      valuation K (D j p : K) < valuation K (D j q : K) := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun q => ?_
    by_cases h : B.coordinateBlock p < B.coordinateBlock q
    · have hlt := eventually_separated K (a (B.coordinateBlock p)) (a (B.coordinateBlock q))
        (ha h) (d (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2)
        (d (B.indexEquiv.symm q).1 (B.indexEquiv.symm q).2)
      filter_upwards [hlt] with j hj _
      change valuation K (φ (↑(a (B.coordinateBlock p) ^ j)) *
          (d (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2 : K)) <
        valuation K (φ (↑(a (B.coordinateBlock q) ^ j)) *
          (d (B.indexEquiv.symm q).1 (B.indexEquiv.symm q).2 : K))
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, map_pow]
      exact hj
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hsep] with j hj
  let y := z ^ j * x
  have hy (i : Fin B.length) : y i = scalar (a i ^ j) * x i := by
    rw [map_pow]
    rfl
  have hdiag : (B.leviEmbedding K s)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F y) *
      B.leviEmbedding K s = diagonalUnits (D j) := by
    rw [map_leviEmbedding, ← map_inv, ← map_mul, ← map_mul, ← leviEmbedding_diagonalUnits B (e j)]
    apply congrArg (B.leviEmbedding K)
    funext i
    simp only [Pi.mul_apply, Pi.inv_apply, hy]
    exact diagonalize_translate φ (x i) (s i) (d i) (hsdiag i) (a i ^ j)
  have hreg : IsRegularSemisimple (B.leviEmbedding F y) := by
    apply (regular_iff_injective φ _ (B.leviEmbedding K s) (fun p => (D j p : K))
      (by rw [hdiag, diagonalUnits_val])).mpr
    apply concat_injective B (e j) _ hj
    intro i k l h
    exact hinj i (congrArg Units.val (mul_left_cancel h))
  refine ⟨hreg, ?_, ?_⟩
  · intro t ht
    apply glCentralizer_le_leviSubgroup_of_isRegularSemisimple B y hreg
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff, ← ht]
    exact ((Commute.refl t).pow_right n).eq
  · have hw := weylDiscriminant_eq_block_prod_inv_modulus B φ
      (FiniteExtension.algebraMap_vle_iff F K) y s (D j) hdiag hj
    refine (weyl_half_modulus B y hw).trans ?_
    apply Finset.prod_congr rfl
    intro i _
    rw [hy, kpWeylDiscriminantFactor, weylDiscriminant_scalar_mul]
    rfl

end Langlands.KazhdanPatterson
