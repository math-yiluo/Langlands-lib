import Langlands.BaseChange.RelativeParabolicDiscriminant
import Langlands.Representation.Jacquet.SlopeDiscriminant
import Langlands.BaseChange.RegularLeviNormRepresentative
import Langlands.BaseChange.WeylTorusConjugatorHeight

/-!
# The Weyl discriminant of a block-Levi element

For a standard block Levi `M` of `GL_n` and `m ∈ M(F)` which is diagonalizable over a field
extension by a Levi element, `D_G(m) = ∏_i D_{GL_{n_i}}(m_i) · det(1 - Ad(m)⁻¹; 𝔤/𝔪)`.
-/

noncomputable section

namespace Langlands.BaseChange

open Langlands.GeneralLinear Langlands.GeneralLinear.Iwasawa

universe u v

variable {n : ℕ} (B : BlockShape n)

section Matrix

variable (K : Type u) [Field K]

/-- The basis of the relative Lie quotient `𝔤/𝔪` given by the elementary matrices at the
off-block positions. -/
def relativeLieBasis : Module.Basis (OffBlockPosition B) K (RelativeParabolicLieQuotient B K) :=
  (Pi.basisFun K (OffBlockPosition B)).map (relativeParabolicLieCoordinates B K).symm

theorem relativeLieBasis_repr (x : RelativeParabolicLieQuotient B K) (p : OffBlockPosition B) :
    (relativeLieBasis B K).repr x p = relativeParabolicLieCoordinates B K x p := by
  simp [relativeLieBasis]

theorem relativeLieBasis_apply (p : OffBlockPosition B) :
    relativeLieBasis B K p = Submodule.Quotient.mk (Matrix.single p.val.1 p.val.2 (1 : K)) := by
  apply (relativeParabolicLieCoordinates B K).injective
  rw [relativeParabolicLieCoordinates_mk]
  funext q
  simp only [relativeLieBasis, Module.Basis.map_apply, Pi.basisFun_apply,
    LinearEquiv.apply_symm_apply, offBlockEntries_apply]
  by_cases h : q = p
  · subst h
    simp
  · rw [Pi.single_eq_of_ne h, Matrix.single_apply_of_ne]
    intro h'
    exact h (Subtype.ext (Prod.ext h'.1.symm h'.2.symm))

/-- The matrix of `Ad(m)` on `𝔤/𝔪` in the off-block basis. -/
theorem toMatrix_relativeParabolicAdjoint_apply (m : B.Levi K) (p q : OffBlockPosition B) :
    LinearMap.toMatrix (relativeLieBasis B K) (relativeLieBasis B K)
        (relativeParabolicAdjoint B K m) p q =
      B.leviEmbedding K m p.val.1 q.val.1 * B.leviEmbedding K m⁻¹ q.val.2 p.val.2 := by
  rw [LinearMap.toMatrix_apply, relativeLieBasis_repr, relativeLieBasis_apply,
    relativeParabolicAdjoint_mk, relativeParabolicLieCoordinates_mk, offBlockEntries_apply,
    linearAdjoint_apply, ← map_inv, Matrix.mul_apply, Finset.sum_eq_single q.val.2]
  · rw [Matrix.mul_apply, Finset.sum_eq_single q.val.1]
    · simp
    · intro k _ hk
      rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hk h.1.symm), mul_zero]
    · simp
  · intro k _ hk
    rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
    intro j _
    rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hk h.2.symm), mul_zero]
  · simp

/-- `Ad` on `𝔤/𝔪` is multiplicative. -/
theorem relativeParabolicAdjoint_mul (x y : B.Levi K) :
    relativeParabolicAdjoint B K (x * y) =
      relativeParabolicAdjoint B K x * relativeParabolicAdjoint B K y := by
  apply LinearMap.ext
  intro a
  refine Submodule.Quotient.induction_on (blockDiagonalLieSubmodule B K) a ?_
  intro X
  rw [Module.End.mul_apply, relativeParabolicAdjoint_mk, relativeParabolicAdjoint_mk,
    relativeParabolicAdjoint_mk]
  congr 1
  simp [linearAdjoint, mul_inv_rev, mul_assoc]

theorem relativeParabolicAdjoint_one :
    relativeParabolicAdjoint B K 1 = 1 := by
  apply LinearMap.ext
  intro a
  refine Submodule.Quotient.induction_on (blockDiagonalLieSubmodule B K) a ?_
  intro X
  rw [relativeParabolicAdjoint_mk]
  simp [linearAdjoint]

/-- The relative discriminant as a matrix determinant. -/
theorem relativeParabolicDiscriminant_eq_det (m : B.Levi K) :
    relativeParabolicDiscriminant B K m =
      (1 - LinearMap.toMatrix (relativeLieBasis B K) (relativeLieBasis B K)
        (relativeParabolicAdjoint B K m⁻¹)).det := by
  rw [relativeParabolicDiscriminant, ← LinearMap.det_toMatrix (relativeLieBasis B K), map_sub,
    LinearMap.toMatrix_id]

/-- The relative discriminant is invariant under conjugation in the Levi. -/
theorem relativeParabolicDiscriminant_conj (h x : B.Levi K) :
    relativeParabolicDiscriminant B K (h * x * h⁻¹) = relativeParabolicDiscriminant B K x := by
  let A : B.Levi K → Matrix (OffBlockPosition B) (OffBlockPosition B) K := fun y =>
    LinearMap.toMatrix (relativeLieBasis B K) (relativeLieBasis B K) (relativeParabolicAdjoint B K y)
  have hA (y z : B.Levi K) : A (y * z) = A y * A z := by
    simp only [A, relativeParabolicAdjoint_mul, LinearMap.toMatrix_mul]
  have hA1 : A 1 = 1 := by
    simp only [A, relativeParabolicAdjoint_one, LinearMap.toMatrix_one]
  have hinv : A h * A h⁻¹ = 1 := by rw [← hA, mul_inv_cancel, hA1]
  rw [relativeParabolicDiscriminant_eq_det, relativeParabolicDiscriminant_eq_det]
  change (1 - A (h * x * h⁻¹)⁻¹).det = (1 - A x⁻¹).det
  have hconj : 1 - A (h * x * h⁻¹)⁻¹ = A h * (1 - A x⁻¹) * A h⁻¹ := by
    rw [show (h * x * h⁻¹)⁻¹ = h * x⁻¹ * h⁻¹ by group, hA, hA, mul_sub, sub_mul, mul_one, hinv]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_comm (A h).det, mul_assoc, ← Matrix.det_mul,
    hinv, Matrix.det_one, mul_one]

/-- The relative discriminant of a Levi element with diagonal blocks. -/
theorem relativeParabolicDiscriminant_diagonalUnits (e : ∀ j, Fin (B.size j) → Kˣ) :
    relativeParabolicDiscriminant B K (fun j => diagonalUnits (e j)) =
      ∏ p : OffBlockPosition B,
        (1 - (e (B.indexEquiv.symm p.val.2).1 (B.indexEquiv.symm p.val.2).2 : K) /
          e (B.indexEquiv.symm p.val.1).1 (B.indexEquiv.symm p.val.1).2) := by
  classical
  set d : Fin n → Kˣ := fun x => e (B.indexEquiv.symm x).1 (B.indexEquiv.symm x).2
  have hlev := Jacquet.leviEmbedding_diagonalUnits B e
  have hlevinv : B.leviEmbedding K (fun j => diagonalUnits (e j))⁻¹ = diagonalUnits d⁻¹ := by
    rw [map_inv, hlev, ← map_inv]
  have hmat : LinearMap.toMatrix (relativeLieBasis B K) (relativeLieBasis B K)
      (relativeParabolicAdjoint B K (fun j => diagonalUnits (e j))⁻¹) =
        Matrix.diagonal fun p : OffBlockPosition B => (d p.val.2 : K) / d p.val.1 := by
    ext p q
    rw [toMatrix_relativeParabolicAdjoint_apply, inv_inv, hlevinv, hlev]
    change (diagonalUnits d⁻¹ : GeneralLinear n K).val p.val.1 q.val.1 *
      (diagonalUnits d : GeneralLinear n K).val q.val.2 p.val.2 = _
    rw [diagonalUnits_val, diagonalUnits_val, Matrix.diagonal_apply, Matrix.diagonal_apply,
      Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq
      simp [div_eq_mul_inv, mul_comm]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpq)]
      by_cases h1 : p.val.1 = q.val.1
      · have h2 : q.val.2 ≠ p.val.2 := fun h2 => hpq (Subtype.ext (Prod.ext h1 h2.symm))
        simp [h2]
      · simp [h1]
  rw [relativeParabolicDiscriminant_eq_det, hmat, ← Matrix.diagonal_one, Matrix.diagonal_sub,
    Matrix.det_diagonal]

end Matrix

section BaseChange

variable {F : Type u} [Field F] {E : Type v} [Field E]

/-- The relative discriminant commutes with ring homomorphisms of fields. -/
theorem map_relativeParabolicDiscriminant (φ : F →+* E) (m : B.Levi F) :
    φ (relativeParabolicDiscriminant B F m) =
      relativeParabolicDiscriminant B E (fun j => Matrix.GeneralLinearGroup.map φ (m j)) := by
  rw [relativeParabolicDiscriminant_eq_det, relativeParabolicDiscriminant_eq_det, RingHom.map_det]
  congr 1
  ext p q
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.sub_apply,
    map_sub, toMatrix_relativeParabolicAdjoint_apply, toMatrix_relativeParabolicAdjoint_apply,
    inv_inv, inv_inv]
  congr 1
  · by_cases h : p = q
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]
  · have hmap (x : B.Levi F) (a b : Fin n) : φ (B.leviEmbedding F x a b) =
        B.leviEmbedding E (fun j => Matrix.GeneralLinearGroup.map φ (x j)) a b := by
      rw [← Jacquet.map_leviEmbedding]
      rfl
    have hinvmap : (fun j => Matrix.GeneralLinearGroup.map φ (m j))⁻¹ =
        fun j => Matrix.GeneralLinearGroup.map φ (m⁻¹ j) := by
      funext j
      simp [map_inv]
    rw [map_mul, hmap, hmap, hinvmap]

end BaseChange

section Split

variable {R : Type*} [CommMonoid R]

/-- The off-diagonal pairs of coordinates split into the pairs inside each block and the
off-block pairs. -/
theorem prod_offDiag_eq_blocks_mul (f : Fin n × Fin n → R) :
    ∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p =
      (∏ i, ∏ q ∈ (Finset.univ : Finset (Fin (B.size i))).offDiag,
          f (B.indexEquiv ⟨i, q.1⟩, B.indexEquiv ⟨i, q.2⟩)) *
        ∏ p : OffBlockPosition B, f p.val := by
  classical
  have hsplit (x z : Fin n) : (if x = z then 1 else f (x, z)) =
      (if B.coordinateBlock x = B.coordinateBlock z then (if x = z then 1 else f (x, z)) else 1) *
        (if B.coordinateBlock x = B.coordinateBlock z then 1 else f (x, z)) := by
    by_cases hxz : x = z
    · subst hxz
      simp
    · by_cases hb : B.coordinateBlock x = B.coordinateBlock z <;> simp [hxz, hb]
  rw [Jacquet.prod_offDiag_eq_prod_prod]
  rw [Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun z _ => hsplit x z]
  simp only [Finset.prod_mul_distrib]
  congr 1
  · rw [← B.indexEquiv.prod_comp, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Jacquet.prod_offDiag_eq_prod_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← B.indexEquiv.prod_comp, Fintype.prod_sigma, Finset.prod_eq_single i]
    · refine Finset.prod_congr rfl fun b _ => ?_
      have hblk : B.coordinateBlock (B.indexEquiv ⟨i, a⟩) =
          B.coordinateBlock (B.indexEquiv ⟨i, b⟩) := by
        simp only [BlockShape.coordinateBlock, Equiv.symm_apply_apply]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hblk)]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      · have hne : B.indexEquiv ⟨i, a⟩ ≠ B.indexEquiv ⟨i, b⟩ := fun h =>
          hab (eq_of_heq (Sigma.mk.inj_iff.mp (B.indexEquiv.injective h)).2)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
          ite_eq_right_of_eq_false _ _ (eq_false hab)]
    · intro j _ hj
      refine Finset.prod_eq_one fun b _ => ?_
      have hblk : B.coordinateBlock (B.indexEquiv ⟨i, a⟩) ≠
          B.coordinateBlock (B.indexEquiv ⟨j, b⟩) := by
        simp only [BlockShape.coordinateBlock, Equiv.symm_apply_apply]
        exact Ne.symm hj
      rw [ite_eq_right_of_eq_false _ _ (eq_false hblk)]
    · simp
  · rw [← Fintype.prod_prod_type']
    simp only [Prod.mk.eta]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
    exact Finset.prod_subtype _ (fun p => by simp) _

end Split

section Discriminant

variable {F : Type u} [Field F] {E : Type v} [Field E]

/-- **The Weyl discriminant of a block-Levi element.** If `h⁻¹ φ(m) h = diag(d)` over a field
`E` with `h` in the Levi, then `D_G(m) = ∏_i D(m_i) · det(1 - Ad(m)⁻¹; 𝔤/𝔪)`. -/
theorem weylDiscriminant_leviEmbedding_of_conj (φ : F →+* E) (m : B.Levi F) (h : B.Levi E)
    (d : Fin n → Eˣ)
    (hd : (B.leviEmbedding E h)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F m) *
      B.leviEmbedding E h = diagonalUnits d) :
    weylDiscriminant (B.leviEmbedding F m) =
      (∏ i, weylDiscriminant (m i)) * relativeParabolicDiscriminant B F m := by
  classical
  apply φ.injective
  rw [map_mul, map_prod, map_weylDiscriminant_eq_prod_of_conj φ _ _ d hd,
    prod_offDiag_eq_blocks_mul B]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_weylDiscriminant_eq_prod_of_conj φ (m i) (h i) _
      (Jacquet.conj_block_eq_diagonalUnits B φ m h d hd i)]
  · let δ : B.Levi E := fun j => diagonalUnits fun a => d (B.indexEquiv ⟨j, a⟩)
    have hm : (fun j => Matrix.GeneralLinearGroup.map φ (m j)) = h * δ * h⁻¹ := by
      funext j
      have := Jacquet.conj_block_eq_diagonalUnits B φ m h d hd j
      change Matrix.GeneralLinearGroup.map φ (m j) =
        h j * (diagonalUnits fun a => d (B.indexEquiv ⟨j, a⟩)) * (h j)⁻¹
      rw [← this]
      group
    rw [map_relativeParabolicDiscriminant, hm, relativeParabolicDiscriminant_conj,
      relativeParabolicDiscriminant_diagonalUnits]
    simp only [Sigma.eta, Equiv.apply_symm_apply]
    let s : OffBlockPosition B ≃ OffBlockPosition B :=
      { toFun := fun p => ⟨p.val.swap, p.property.symm⟩
        invFun := fun p => ⟨p.val.swap, p.property.symm⟩
        left_inv := fun p => Subtype.ext (Prod.swap_swap p.val)
        right_inv := fun p => Subtype.ext (Prod.swap_swap p.val) }
    exact (Fintype.prod_equiv s _ _ fun p => rfl)

/-- **The Weyl discriminant of a block-Levi element with regular semisimple blocks**:
`D_G(m) = ∏_i D(m_i) · det(1 - Ad(m)⁻¹; 𝔤/𝔪)`. The blocks are diagonalized over a splitting
field of the characteristic polynomial of `m`. -/
theorem weylDiscriminant_leviEmbedding (m : B.Levi F)
    (hm : ∀ i, JacquetLanglands.IsRegularSemisimple (m i)) :
    weylDiscriminant (B.leviEmbedding F m) =
      (∏ i, weylDiscriminant (m i)) * relativeParabolicDiscriminant B F m := by
  classical
  let P := ((B.leviEmbedding F m : GeneralLinear n F) : Matrix (Fin n) (Fin n) F).charpoly
  let E := P.SplittingField
  let ι := algebraMap F E
  have hP : P = ∏ i, ((m i : GeneralLinear (B.size i) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F).charpoly :=
    charpoly_leviEmbedding B m
  have hPs : (P.map ι).Splits := Polynomial.SplittingField.splits _
  have hPne : P.map ι ≠ 0 := (Polynomial.Monic.map ι (Matrix.charpoly_monic _)).ne_zero
  have hsep (i : Fin B.length) : (((m i : GeneralLinear (B.size i) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F).map ι).charpoly.Separable := by
    rw [Matrix.charpoly_map]
    exact (hm i).map
  have hsplit (i : Fin B.length) : (((m i : GeneralLinear (B.size i) F) :
      Matrix (Fin (B.size i)) (Fin (B.size i)) F).map ι).charpoly.Splits := by
    rw [Matrix.charpoly_map]
    refine hPs.of_dvd hPne (Polynomial.map_dvd ι ?_)
    rw [hP]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose q d _ hq using fun i => WeylTorus.exists_mul_eq_diagonal_mul _ (hsep i) (hsplit i)
  -- the diagonalized blocks
  have hconj (i : Fin B.length) :
      ((q i : Matrix (Fin (B.size i)) (Fin (B.size i)) E) *
        ((m i : GeneralLinear (B.size i) F) : Matrix (Fin (B.size i)) (Fin (B.size i)) F).map ι *
          ((q i)⁻¹ : GL (Fin (B.size i)) E)) = Matrix.diagonal (d i) := by
    rw [hq i, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hne (i : Fin B.length) (j : Fin (B.size i)) : d i j ≠ 0 := by
    have hdet := congrArg Matrix.det (hconj i)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
    have h1 : (q i : Matrix (Fin (B.size i)) (Fin (B.size i)) E).det *
        (((q i)⁻¹ : GL (Fin (B.size i)) E) : Matrix (Fin (B.size i)) (Fin (B.size i)) E).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    have h2 : (((m i : GeneralLinear (B.size i) F) :
        Matrix (Fin (B.size i)) (Fin (B.size i)) F).map ι).det ≠ 0 := by
      have he : ((m i : GeneralLinear (B.size i) F) :
          Matrix (Fin (B.size i)) (Fin (B.size i)) F).map ι =
          ((Matrix.GeneralLinearGroup.map ι (m i) : GL (Fin (B.size i)) E) :
            Matrix (Fin (B.size i)) (Fin (B.size i)) E) := rfl
      rw [he, ← Matrix.GeneralLinearGroup.val_det_apply]
      exact Units.ne_zero _
    have hprod : ∏ j, d i j ≠ 0 := by
      rw [← hdet, mul_right_comm, h1, one_mul]
      exact h2
    exact Finset.prod_ne_zero_iff.mp hprod j (Finset.mem_univ j)
  let u : ∀ i, Fin (B.size i) → Eˣ := fun i j => Units.mk0 (d i j) (hne i j)
  let h : B.Levi E := fun i => (q i)⁻¹
  have hblock (i : Fin B.length) : (h i)⁻¹ * Matrix.GeneralLinearGroup.map ι (m i) * h i =
      diagonalUnits (u i) := by
    apply Units.ext
    rw [diagonalUnits_val]
    simp only [h, inv_inv, Units.val_mul]
    rw [show (fun j => ((u i j : Eˣ) : E)) = d i from funext fun j => Units.val_mk0 _, ← hconj i]
    rfl
  apply weylDiscriminant_leviEmbedding_of_conj B ι m h
    (fun x => u (B.indexEquiv.symm x).1 (B.indexEquiv.symm x).2)
  rw [← Jacquet.leviEmbedding_diagonalUnits B u, Jacquet.map_leviEmbedding, ← map_inv, ← map_mul,
    ← map_mul]
  congr 1
  funext i
  exact hblock i

end Discriminant

end Langlands.BaseChange
