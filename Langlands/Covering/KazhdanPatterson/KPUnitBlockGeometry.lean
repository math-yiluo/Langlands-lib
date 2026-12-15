import Langlands.BaseChange.CentralScalarTranslation
import Langlands.BaseChange.CompactSlopeCutoff
import Langlands.Covering.KazhdanPatterson.KPContractingBlockGeometryStatement
import Langlands.BaseChange.KappaJacquetChamberWeyl
import Langlands.BaseChange.GeneralLinearConjugationInduction
import Langlands.BaseChange.LeviClassSystem
import Langlands.BaseChange.WeylTorusConjugatorHeight
import Langlands.LocalField.FiniteExtension

/-! # Uniform separation of translated blocks on the unit-root locus -/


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

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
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

/-- A clopen neighborhood on which every eigenvalue has valuation one. -/
theorem kpUnitSlope_nhds (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r : ℕ) :
    compactSlopeSet r (1 : Fˣ) 1 ∈ nhds (1 : GeneralLinear r F) := by
  apply (isClopen_compactSlopeSet r 1 1).isOpen.mem_nhds
  apply (mem_compactSlopeSet_iff_diagonal (RingHom.id F) (fun _ _ => Iff.rfl) 1 1 1 1 1
    (by rw [map_one,map_one]; simp)).mpr
  simp

/-- On the unit-root locus, strict ordering of the translating valuations
suffices for separation and exact cancellation of the cross-block factors. -/
def KPUnitBlockGeometryStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r : ℕ) (B : BlockShape r)
    (x : B.Levi F), B.leviEmbedding F x ∈ compactSlopeSet r (1 : Fˣ) 1 →
    ∀ a : Fin B.length → Fˣ, StrictMono (fun i => valuation F (a i : F)) →
    let y := B.blockScalarLevi F a * x
    (IsRegularSemisimple (B.leviEmbedding F y) ↔ ∀ i, IsRegularSemisimple (x i)) ∧
    ((∀ i, IsRegularSemisimple (x i)) →
      (kpWeylDiscriminantFactor (B.leviEmbedding F y) : ℂ) *
        ((LocalFieldData.ofInstances F).leviHalfModulus B y : ℂ) =
      ∏ i, (kpWeylDiscriminantFactor (x i) : ℂ))

theorem kpUnitBlockGeometry : KPUnitBlockGeometryStatement := by
  intro F _ _ _ _ _ r B x hu a ha y
  have hy (i : Fin B.length) : y i = scalar (a i) * x i := rfl
  have h₁ (h : IsRegularSemisimple (B.leviEmbedding F y)) (i) : IsRegularSemisimple (x i) := by
    have hi := isRegularSemisimple_block B h i
    rw [hy] at hi
    simpa using isRegularSemisimple_scalar_mul hi (a i)⁻¹
  suffices h : (∀ i, IsRegularSemisimple (x i)) → IsRegularSemisimple (B.leviEmbedding F y) ∧
      (kpWeylDiscriminantFactor (B.leviEmbedding F y) : ℂ) *
        ((LocalFieldData.ofInstances F).leviHalfModulus B y : ℂ) =
      ∏ i, (kpWeylDiscriminantFactor (x i) : ℂ) from
    ⟨⟨h₁,fun hx => (h hx).1⟩,fun hx => (h hx).2⟩
  intro hx
  let P := (B.leviEmbedding F x).val.charpoly
  let K := P.SplittingField
  let φ := algebraMap F K
  let := FiniteExtension.valuativeRel F K
  have hs : (P.map φ).Splits := SplittingField.splits _
  have hsplit (i : Fin B.length) : ((x i).val.charpoly.map φ).Splits :=
    hs.of_dvd ((Matrix.charpoly_monic _).map φ).ne_zero
      (Polynomial.map_dvd _ (charpoly_dvd_of_leviEmbedding B x i))
  choose s d hsdiag hinj using fun i => regular_diagonalization φ (x i) (hx i) (hsplit i)
  let D₀ (p : Fin r) := d (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2
  have hd₀ : (B.leviEmbedding K s)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F x) *
      B.leviEmbedding K s = diagonalUnits D₀ := by
    rw [map_leviEmbedding, ← map_inv, ← map_mul, ← map_mul, ← leviEmbedding_diagonalUnits B d]
    exact congrArg (B.leviEmbedding K) (funext hsdiag)
  have hv (p : Fin r) : valuation K (D₀ p : K) = 1 := by
    simpa using (mem_compactSlopeSet_iff_diagonal φ (FiniteExtension.algebraMap_vle_iff F K)
      1 1 _ _ _ hd₀).mp hu p
  let e (i : Fin B.length) (k : Fin (B.size i)) := Units.map φ.toMonoidHom (a i) * d i k
  let D (p : Fin r) := e (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2
  have he (p : Fin r) : valuation K (D p : K) = valuation K (φ (a (B.coordinateBlock p) : F)) := by
    change valuation K (φ (a (B.coordinateBlock p) : F) * (D₀ p : K)) = _
    rw [map_mul,hv,mul_one]
  have hj (p q : Fin r) (hlt : B.coordinateBlock p < B.coordinateBlock q) :
      valuation K (D p : K) < valuation K (D q : K) := by
    rw [he,he]
    apply lt_of_not_ge
    rw [← Valuation.vle_iff_le (valuation K),FiniteExtension.algebraMap_vle_iff F K,
      Valuation.vle_iff_le (valuation F)]
    exact (ha hlt).not_ge
  have hdiag : (B.leviEmbedding K s)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F y) *
      B.leviEmbedding K s = diagonalUnits D := by
    rw [map_leviEmbedding, ← map_inv, ← map_mul, ← map_mul, ← leviEmbedding_diagonalUnits B e]
    apply congrArg (B.leviEmbedding K)
    funext i
    simp only [Pi.mul_apply, Pi.inv_apply, hy]
    exact diagonalize_translate φ (x i) (s i) (d i) (hsdiag i) (a i)
  have hreg : IsRegularSemisimple (B.leviEmbedding F y) := by
    apply (regular_iff_injective φ _ (B.leviEmbedding K s) (fun p => (D p : K))
      (by rw [hdiag, diagonalUnits_val])).mpr
    apply concat_injective B e _ hj
    intro i k l h
    exact hinj i (congrArg Units.val (mul_left_cancel h))
  refine ⟨hreg,?_⟩
  · have hw := weylDiscriminant_eq_block_prod_inv_modulus B φ
      (FiniteExtension.algebraMap_vle_iff F K) y s D hdiag hj
    refine (weyl_half_modulus B y hw).trans ?_
    apply Finset.prod_congr rfl
    intro i _
    rw [hy, kpWeylDiscriminantFactor, weylDiscriminant_scalar_mul]
    rfl

#check KPUnitBlockGeometryStatement
#check kpUnitSlope_nhds
end Langlands.KazhdanPatterson
