import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Langlands.Representation.Jacquet.CoprimeBlockConjugation
import Langlands.LocalField.ResidueNormalization

/-! # The Weyl discriminant of a block-Levi element with ordered eigenvalue slopes

Let `m = diag(m_1, …, m_r)` lie in a standard block Levi of `GL_n(F)` and suppose that over a
valued extension `E` a block-Levi element diagonalizes `m`, with every eigenvalue of an earlier
block of strictly smaller valuation than every eigenvalue of a later block. Then
`|D_G(m)| = ∏_i |D(m_i)| · ∏_{i < j} |det m_j|^{n_i} / |det m_i|^{n_j}` for the normalized
absolute value of a nonarchimedean local field `F`. See the paired Markdown.
-/

noncomputable section

open Polynomial

namespace Langlands.Jacquet

open Langlands.JacquetLanglands Langlands.GeneralLinear Langlands.BaseChange

universe u v

/-- A product over the off-diagonal pairs is a double product with trivial diagonal factors. -/
theorem prod_offDiag_eq_prod_prod {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]
    (f : α × α → M) :
    ∏ p ∈ (Finset.univ : Finset α).offDiag, f p =
      ∏ x, ∏ z, if x = z then 1 else f (x, z) := by
  have hoff : (Finset.univ : Finset α).offDiag =
      (Finset.univ ×ˢ Finset.univ).filter (fun p : α × α => p.1 ≠ p.2) := by
    ext p
    simp [Finset.mem_offDiag]
  rw [hoff, Finset.prod_filter, Finset.prod_product]
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun z _ => ?_
  by_cases h : x = z <;> simp [h]

/-- A double product of quotients is a quotient of powers of products. -/
theorem prod_prod_div {M : Type*} [DivisionCommMonoid M] {k l : ℕ} (a : Fin k → M)
    (b : Fin l → M) :
    ∏ j, ∏ j', a j / b j' = (∏ j, a j) ^ l / (∏ j', b j') ^ k := by
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow]

section Valuation

variable {E : Type v} [Field E] [ValuativeRel E]

/-- If `v a < v b`, then `1 - a / b` has valuation one. -/
theorem valuation_one_sub_div_of_lt {a b : E} (hb : b ≠ 0)
    (h : ValuativeRel.valuation E a < ValuativeRel.valuation E b) :
    ValuativeRel.valuation E (1 - a / b) = 1 := by
  have hb' : ValuativeRel.valuation E b ≠ 0 := (_root_.map_ne_zero _).mpr hb
  rw [one_sub_div hb, map_div₀, Valuation.map_sub_eq_of_lt_left _ h, div_self hb']

/-- If `v b < v a`, then `1 - a / b` has the valuation of `a / b`. -/
theorem valuation_one_sub_div_of_gt {a b : E} (hb : b ≠ 0)
    (h : ValuativeRel.valuation E b < ValuativeRel.valuation E a) :
    ValuativeRel.valuation E (1 - a / b) = ValuativeRel.valuation E (a / b) := by
  rw [one_sub_div hb, map_div₀, map_div₀, Valuation.map_sub_eq_of_lt_right _ h]

end Valuation

section Blocks

variable {F : Type u} [Field F] {E : Type v} [Field E] {n : ℕ} (B : BlockShape n)

/-- If a block-Levi element over `E` conjugates the image of a block-Levi element `ℓ` over `F`
to a diagonal matrix, the corresponding blocks conjugate each `ℓ i` to the diagonal matrix of
the eigenvalues in that block. -/
theorem conj_block_eq_diagonalUnits (φ : F →+* E) (ℓ : B.Levi F) (h : B.Levi E)
    (d : Fin n → Eˣ)
    (hd : (B.leviEmbedding E h)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F ℓ) *
      B.leviEmbedding E h = Iwasawa.diagonalUnits d) (i : Fin B.length) :
    (h i)⁻¹ * Matrix.GeneralLinearGroup.map φ (ℓ i) * h i =
      Iwasawa.diagonalUnits fun j => d (B.indexEquiv ⟨i, j⟩) := by
  have hglob : B.leviEmbedding E (h⁻¹ * (fun j => Matrix.GeneralLinearGroup.map φ (ℓ j)) * h) =
      B.leviEmbedding E (fun j => Iwasawa.diagonalUnits fun a => d (B.indexEquiv ⟨j, a⟩)) := by
    rw [map_mul, map_mul, map_inv, ← map_leviEmbedding, hd, leviEmbedding_diagonalUnits]
    congr 1
    funext x
    simp only [Sigma.eta, Equiv.apply_symm_apply]
  exact congrFun (B.leviEmbedding_injective E hglob) i

/-- Under the same conjugation, `φ` maps the determinant of a block to the product of its
eigenvalues. -/
theorem map_det_block_eq_prod (φ : F →+* E) (ℓ : B.Levi F) (h : B.Levi E) (d : Fin n → Eˣ)
    (hd : (B.leviEmbedding E h)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F ℓ) *
      B.leviEmbedding E h = Iwasawa.diagonalUnits d) (i : Fin B.length) :
    φ ((ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det) =
      ∏ j, (d (B.indexEquiv ⟨i, j⟩) : E) := by
  have h1 := congrArg (fun g : GeneralLinear (B.size i) E => Matrix.GeneralLinearGroup.det g)
    (conj_block_eq_diagonalUnits B φ ℓ h d hd i)
  simp only [map_mul, map_inv] at h1
  rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul] at h1
  have h2 := congrArg Units.val h1
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply,
    Iwasawa.diagonalUnits_val, Matrix.det_diagonal] at h2
  rw [← h2, RingHom.map_det]
  rfl

end Blocks

section Discriminant

variable {F : Type u} [Field F] [ValuativeRel F] {E : Type v} [Field E] [ValuativeRel E]
  {n : ℕ} (B : BlockShape n)

/-- The valuation of the Weyl discriminant of a block-Levi element whose eigenvalue
valuations strictly increase from block to block: it is the valuation of the product of the
block discriminants times `∏_{i < j} det(ℓ j)^{n_i} / det(ℓ i)^{n_j}`. -/
theorem valuation_weylDiscriminant_leviEmbedding (φ : F →+* E)
    (hφ : ∀ a b : F, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b)
    (ℓ : B.Levi F) (h : B.Levi E) (d : Fin n → Eˣ)
    (hd : (B.leviEmbedding E h)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F ℓ) *
      B.leviEmbedding E h = Iwasawa.diagonalUnits d)
    (hv : ∀ x z, B.coordinateBlock x < B.coordinateBlock z →
      ValuativeRel.valuation E (d x : E) < ValuativeRel.valuation E (d z : E)) :
    ValuativeRel.valuation F (weylDiscriminant (B.leviEmbedding F ℓ)) =
      ValuativeRel.valuation F ((∏ i, weylDiscriminant (ℓ i)) *
        ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j),
          (ℓ j : Matrix (Fin (B.size j)) (Fin (B.size j)) F).det ^ B.size i /
            (ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det ^ B.size j) := by
  classical
  let v := ValuativeRel.valuation E
  let e := B.indexEquiv
  let t : ∀ i : Fin B.length, Fin (B.size i) → Eˣ := fun i j => d (e ⟨i, j⟩)
  have ht : ∀ i j i' j', i < i' → v (t i j : E) < v (t i' j' : E) := by
    intro i j i' j' hii'
    apply hv
    simpa only [BlockShape.coordinateBlock, e, Equiv.symm_apply_apply] using hii'
  -- The two sides agree after applying `φ` and the valuation of `E`.
  have hE : v (φ (weylDiscriminant (B.leviEmbedding F ℓ))) =
      v (φ ((∏ i, weylDiscriminant (ℓ i)) *
        ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j),
          (ℓ j : Matrix (Fin (B.size j)) (Fin (B.size j)) F).det ^ B.size i /
            (ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det ^ B.size j)) := by
    have hDi : ∀ i, φ (weylDiscriminant (ℓ i)) =
        ∏ p ∈ (Finset.univ : Finset (Fin (B.size i))).offDiag,
          (1 - (t i p.1 : E) / t i p.2) := fun i =>
      map_weylDiscriminant_eq_prod_of_conj φ (ℓ i) (h i) (t i)
        (conj_block_eq_diagonalUnits B φ ℓ h d hd i)
    have hdet : ∀ i, φ ((ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det) =
        ∏ j, (t i j : E) := map_det_block_eq_prod B φ ℓ h d hd
    have hreindex : ∀ g : Fin n → Fin n → E,
        ∏ x, ∏ z, g x z = ∏ i, ∏ i', ∏ j, ∏ j', g (e ⟨i, j⟩) (e ⟨i', j'⟩) := by
      intro g
      rw [← Equiv.prod_comp e (fun x => ∏ z, g x z), Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hz : ∀ j, ∏ z, g (e ⟨i, j⟩) z = ∏ i', ∏ j', g (e ⟨i, j⟩) (e ⟨i', j'⟩) := fun j => by
        rw [← Equiv.prod_comp e (fun z => g (e ⟨i, j⟩) z), Fintype.prod_sigma]
      rw [Finset.prod_congr rfl fun j _ => hz j]
      exact Finset.prod_comm
    have key : ∀ i i', v (∏ j, ∏ j',
        if e ⟨i, j⟩ = e ⟨i', j'⟩ then (1 : E) else 1 - (t i j : E) / t i' j') =
          (if i = i' then v (φ (weylDiscriminant (ℓ i))) else 1) *
            (if i' < i then v (φ ((ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det ^
              B.size i' / (ℓ i' : Matrix (Fin (B.size i')) (Fin (B.size i')) F).det ^
                B.size i)) else 1) := by
      intro i i'
      rcases lt_trichotomy i i' with hlt | heq | hgt
      · rw [ite_eq_right hlt.ne, ite_eq_right_iff.mpr fun h' => absurd hlt (lt_asymm h'), mul_one,
          map_prod]
        refine Finset.prod_eq_one fun j _ => ?_
        rw [map_prod]
        refine Finset.prod_eq_one fun j' _ => ?_
        have hne : e ⟨i, j⟩ ≠ e ⟨i', j'⟩ := fun h' =>
          hlt.ne (congrArg Sigma.fst (e.injective h'))
        rw [ite_eq_right hne]
        exact valuation_one_sub_div_of_lt (t i' j').ne_zero (ht i j i' j' hlt)
      · subst heq
        rw [ite_eq_left rfl, ite_eq_right_iff.mpr fun h' => absurd h' (lt_irrefl i), mul_one, hDi,
          prod_offDiag_eq_prod_prod]
        congr 1
        refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun j' _ => ?_
        by_cases hjj : j = j'
        · subst hjj
          simp
        · have hne : e ⟨i, j⟩ ≠ e ⟨i, j'⟩ := fun h' => hjj (by
            simpa using e.injective h')
          rw [ite_eq_right hne, ite_eq_right hjj]
      · rw [ite_eq_right hgt.ne', ite_eq_left hgt, one_mul, map_div₀, map_pow, map_pow, hdet, hdet,
          ← prod_prod_div, map_prod, map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_prod, map_prod]
        refine Finset.prod_congr rfl fun j' _ => ?_
        have hne : e ⟨i, j⟩ ≠ e ⟨i', j'⟩ := fun h' =>
          hgt.ne' (congrArg Sigma.fst (e.injective h'))
        rw [ite_eq_right hne]
        exact valuation_one_sub_div_of_gt (t i' j').ne_zero (ht i' j' i j hgt)
    have hLHS : v (∏ i, ∏ i', ∏ j, ∏ j',
        if e ⟨i, j⟩ = e ⟨i', j'⟩ then (1 : E) else 1 - (t i j : E) / t i' j') =
          ∏ i, ∏ i', ((if i = i' then v (φ (weylDiscriminant (ℓ i))) else 1) *
            (if i' < i then v (φ ((ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det ^
              B.size i' / (ℓ i' : Matrix (Fin (B.size i')) (Fin (B.size i')) F).det ^
                B.size i)) else 1)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_prod]
      exact Finset.prod_congr rfl fun i' _ => key i i'
    rw [map_weylDiscriminant_eq_prod_of_conj φ _ (B.leviEmbedding E h) d hd,
      prod_offDiag_eq_prod_prod, hreindex]
    refine hLHS.trans ?_
    simp only [map_mul, map_prod]
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 1
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i' _ => ?_
    rw [Finset.prod_filter]
  -- Transfer from `E` to `F`.
  have hle : ∀ a b : F, ValuativeRel.valuation E (φ a) ≤ ValuativeRel.valuation E (φ b) ↔
      ValuativeRel.valuation F a ≤ ValuativeRel.valuation F b := by
    intro a b
    rw [← (ValuativeRel.valuation E).vle_iff_le, hφ, (ValuativeRel.valuation F).vle_iff_le]
  exact le_antisymm ((hle _ _).mp hE.le) ((hle _ _).mp hE.ge)

end Discriminant

section AbsoluteValue

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The normalized absolute value of a nonarchimedean local field is monotone in the
valuation. -/
theorem residueNormalizedAbsoluteValue_le_of_valuation_le {x y : F}
    (hxy : ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y) :
    LocalField.residueNormalizedAbsoluteValue F x ≤
      LocalField.residueNormalizedAbsoluteValue F y := by
  have hq : (1 : NNReal) < (LocalField.residueCardinality F : NNReal) := by
    exact_mod_cast LocalField.residueCardinality_gt_one F
  apply NNReal.coe_le_coe.mpr
  apply (WithZeroMulInt.toNNReal_strictMono hq).monotone
  change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
      (ValuativeRel.valuation F x) ≤
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
      (ValuativeRel.valuation F y)
  exact (map_le_map_iff (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F)).2 hxy

/-- Elements of equal valuation have equal normalized absolute value. -/
theorem residueNormalizedAbsoluteValue_eq_of_valuation_eq {x y : F}
    (hxy : ValuativeRel.valuation F x = ValuativeRel.valuation F y) :
    LocalField.residueNormalizedAbsoluteValue F x =
      LocalField.residueNormalizedAbsoluteValue F y :=
  le_antisymm (residueNormalizedAbsoluteValue_le_of_valuation_le hxy.le)
    (residueNormalizedAbsoluteValue_le_of_valuation_le hxy.ge)

end AbsoluteValue

/-- **Discriminant of a block-Levi element with ordered slopes.** Let `F` be a nonarchimedean
local field, `φ : F → E` a ring homomorphism into a valued field compatible with the valuative
relations, and `ℓ = (ℓ_i)` an element of the standard block Levi of `GL_n(F)` for the block
shape `B`. Suppose a block-Levi element `h` over `E` conjugates `φ(ℓ)` to `diag(d)` and every
eigenvalue in an earlier block has strictly smaller valuation than every eigenvalue in a later
block. Then, for the normalized absolute value `|·|` of `F`,
`|D(ℓ)| = ∏_i |D(ℓ_i)| · ∏_{i < j} |det ℓ_j|^{n_i} / |det ℓ_i|^{n_j}`. -/
def SlopeDiscriminantStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (E : Type v) [Field E] [ValuativeRel E] (φ : F →+* E),
    (∀ a b : F, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b) →
    ∀ {n : ℕ} (B : BlockShape n) (ℓ : B.Levi F) (h : B.Levi E) (d : Fin n → Eˣ),
      (B.leviEmbedding E h)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F ℓ) *
        B.leviEmbedding E h = Iwasawa.diagonalUnits d →
      (∀ x z, B.coordinateBlock x < B.coordinateBlock z →
        ValuativeRel.valuation E (d x : E) < ValuativeRel.valuation E (d z : E)) →
      LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (B.leviEmbedding F ℓ)) =
        (∏ i, LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (ℓ i))) *
          ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j),
            LocalField.residueNormalizedAbsoluteValue F
                (ℓ j : Matrix (Fin (B.size j)) (Fin (B.size j)) F).det ^ B.size i /
              LocalField.residueNormalizedAbsoluteValue F
                (ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det ^ B.size j

/-- The discriminant of a block-Levi element with ordered slopes factors as stated. -/
theorem slopeDiscriminant : SlopeDiscriminantStatement.{u, v} := by
  intro F _ _ _ _ E _ _ φ hφ n B ℓ h d hd hv
  rw [residueNormalizedAbsoluteValue_eq_of_valuation_eq
    (valuation_weylDiscriminant_leviEmbedding B φ hφ ℓ h d hd hv)]
  simp only [map_mul, map_prod, map_div₀, map_pow]

end Langlands.Jacquet
