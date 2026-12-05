import Langlands.BaseChange.CharacterDiscriminantCentralTranslation
import Langlands.BaseChange.CyclicInductionCentralizer
import Langlands.BaseChange.CyclicInductionSign
import Langlands.BaseChange.CentralScalarTranslation
import Langlands.BaseChange.GeneralLinearInverseDiscriminantLocalIntegrability
import Langlands.BaseChange.OrdinaryWeylDifferential
import Langlands.ClassFieldTheory.Local.NormOrderProof
import Langlands.LocalField.PadicResidueNormalization
import Langlands.Representation.Unramified.HeckeOperators
import Langlands.BaseChange.AuxiliaryMatchingAssembly

/-!
# Central scaling and additive shift of the cyclic induction transfer factor

Let `E/F` be an unramified extension of `p`-adic fields of degree `d`, with `σ` a generator of
its Galois group, and let `Δ = Δ^{H,1}_G Δ^{H,2}_G` be the Henniart–Herb transfer factor
`inductionTransferFactor` for `H = GL_m(E) ⊂ G = GL_{md}(F)`. This module proves

* the central scaling rule `Δ(a γ) = (-1)^{m(d-1) ord a} Δ(γ)` for `a ∈ F^×`;
* the additive shift rule `Δ(γ + c) = |det γ|_E^{(md-m)/2} Δ(γ)` for `c ∈ F` when
  `|det(γ + c)|_E = 1`;
* their combination `Δ(a(1 + x)) = (-1)^{m(d-1) ord a} |det x|_E^{(md-m)/2} Δ(x)` when
  `|det(1 + x)|_E = 1`, which is the transfer-factor comparison of Waldspurger,
  *Sur les intégrales orbitales tordues pour les groupes linéaires: un lemme fondamental*
  (Canad. J. Math. 43 (1991)), lemme VII 6.
-/

noncomputable section

namespace Langlands.BaseChange

open Langlands.JacquetLanglands Langlands.Unramified Langlands.HarmonicAnalysis.UnitConjugation

universe u v

section Algebra

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  {d m : ℕ} (b : Module.Basis (Fin d) F E)

/-- The restriction embedding carries a shift by a base-field scalar to the same shift. -/
theorem restrictionEmbedding_val_of_add_scalar {x y : GeneralLinear m E} {c : F}
    (h : y.val = x.val + Matrix.scalar (Fin m) (algebraMap F E c)) :
    (restrictionEmbedding b m y).val =
      (restrictionEmbedding b m x).val + Matrix.scalar (Fin (m * d)) c := by
  change restrictionMatrixAlgHom b m y.val = restrictionMatrixAlgHom b m x.val + _
  rw [h, map_add]
  exact congrArg (restrictionMatrixAlgHom b m x.val + ·) ((restrictionMatrixAlgHom b m).commutes c)

/-- Regularity of the restriction implies regularity in `GL_m(E)`. -/
theorem isRegularSemisimple_of_regular_restriction {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d)
    {γ : GeneralLinear m E} (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) :
    IsRegularSemisimple γ := by
  have h := (separable_charpoly_entrywiseAut_of_regular_restriction b hσ γ hγ).1 ⟨0, hσ.pos⟩
  simpa only [pow_zero, entrywiseAut_one_apply] using h

private theorem charpolyResultant_order_two_ne_zero {σ : E ≃ₐ[F] E}
    (hσ : IsCyclicAlgebra σ d) (γ : GeneralLinear m E)
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) (k : ℕ) (hd : d = 2 * k) :
    charpolyResultant γ (entrywiseAut (σ ^ k) m γ) ≠ 0 := by
  have hpos := hσ.pos
  let i : Fin d := ⟨0, hpos⟩
  let j : Fin d := ⟨k, by omega⟩
  have hij : i ≠ j := by
    intro h
    have h' : 0 = k := congrArg Fin.val h
    omega
  have h : IsCoprime (entrywiseAut (σ ^ (i : ℕ)) m γ).val.charpoly
      (entrywiseAut (σ ^ (j : ℕ)) m γ).val.charpoly :=
    (separable_charpoly_entrywiseAut_of_regular_restriction b hσ γ hγ).2 hij
  have h0 : entrywiseAut (σ ^ (i : ℕ)) m γ = γ := by
    change entrywiseAut (σ ^ 0) m γ = γ
    rw [pow_zero, entrywiseAut_one_apply]
  rw [h0] at h
  exact Polynomial.resultant_ne_zero _ _ h

end Algebra

section Matrix

variable {K : Type*} [Field K] {n : ℕ}

private theorem charpoly_scalar_mul [Infinite K] (a : Kˣ) (g : GeneralLinear n K) :
    (GeneralLinear.scalar a * g).val.charpoly = g.val.charpoly.scaleRoots (a : K) := by
  have h : (GeneralLinear.scalar a * g).val = (a : K) • g.val := by
    change Matrix.scalar _ (a : K) * g.val = _
    rw [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
  rw [h]
  apply Polynomial.eq_of_infinite_eval_eq
  have hs : ∀ x : K, ((a : K) • g.val).charpoly.eval x =
      (g.val.charpoly.scaleRoots (a : K)).eval x := by
    intro x
    obtain ⟨y, rfl⟩ : ∃ y : K, (a : K) * y = x :=
      ⟨(a : K)⁻¹ * x, by rw [← mul_assoc, mul_inv_cancel₀ a.ne_zero, one_mul]⟩
    rw [Polynomial.scaleRoots_eval_mul, Matrix.charpoly_natDegree_eq_dim, Matrix.eval_charpoly,
      Matrix.eval_charpoly, ← Matrix.det_smul, smul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]
  simp only [hs, Set.ofPred_true]
  exact Set.infinite_univ

private theorem charpolyResultant_scalar_mul [Infinite K] (a : Kˣ) (x y : GeneralLinear n K) :
    charpolyResultant (GeneralLinear.scalar a * x) (GeneralLinear.scalar a * y) =
      (a : K) ^ (n * n) * charpolyResultant x y := by
  unfold charpolyResultant
  rw [charpoly_scalar_mul, charpoly_scalar_mul, Polynomial.resultant_scaleRoots,
    Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

private theorem charpoly_add_scalar_eq_taylor (A : Matrix (Fin n) (Fin n) K) (c : K) :
    (A + Matrix.scalar (Fin n) c).charpoly = A.charpoly.taylor (-c) := by
  rw [Polynomial.taylor_apply, ← Matrix.charpoly_sub_scalar, map_neg, sub_neg_eq_add]

/-- Adding a scalar to an invertible matrix preserves regular semisimplicity, provided the
shifted matrix is also invertible. -/
theorem isRegularSemisimple_of_add_scalar {x y : GeneralLinear n K} {c : K}
    (hy : y.val = x.val + Matrix.scalar (Fin n) c) (hx : IsRegularSemisimple x) :
    IsRegularSemisimple y := by
  change y.val.charpoly.Separable
  rw [hy, charpoly_add_scalar_eq_taylor, Polynomial.separable_def]
  have hderiv : (x.val.charpoly.taylor (-c)).derivative =
      x.val.charpoly.derivative.taylor (-c) := by
    simp [Polynomial.taylor_apply, Polynomial.derivative_comp]
  rw [hderiv]
  exact ((Polynomial.separable_def _).mp hx).map (Polynomial.taylorAlgHom (-c)).toRingHom

/-- A scalar shift leaves the adjoint action unchanged, so the Weyl discriminant changes only
through the determinant: `D(y) det(y)^{n-1} = D(x) det(x)^{n-1}` for `y = x + c`. -/
theorem weylDiscriminant_mul_det_pow_eq_of_add_scalar {x y : GeneralLinear n K} {c : K}
    (hy : y.val = x.val + Matrix.scalar (Fin n) c) (hx : IsRegularSemisimple x) :
    weylDiscriminant y * y.val.det ^ (n - 1) = weylDiscriminant x * x.val.det ^ (n - 1) := by
  have hAd : adjointEndomorphism K y.val = adjointEndomorphism K x.val := by
    apply LinearMap.ext
    intro Z
    have hcomm : Matrix.scalar (Fin n) c * Z = Z * Matrix.scalar (Fin n) c :=
      (Matrix.scalar_commute c (fun r => Commute.all c r) Z).eq
    simp only [hy, adjointEndomorphism_apply, add_mul, mul_add, hcomm]
    abel
  rw [← adjointEta_generalLinear_eq y (isRegularSemisimple_of_add_scalar hy hx),
    ← adjointEta_generalLinear_eq x hx]
  unfold adjointEta
  rw [hAd]

/-- Simultaneous scalar shifts preserve the resultant of characteristic polynomials. -/
theorem charpolyResultant_eq_of_add_scalar {x y x' y' : GeneralLinear n K} {c : K}
    (hx : x'.val = x.val + Matrix.scalar (Fin n) c)
    (hy : y'.val = y.val + Matrix.scalar (Fin n) c) :
    charpolyResultant x' y' = charpolyResultant x y := by
  change Polynomial.resultant x'.val.charpoly y'.val.charpoly =
    Polynomial.resultant x.val.charpoly y.val.charpoly
  rw [hx, hy, charpoly_add_scalar_eq_taylor, charpoly_add_scalar_eq_taylor,
    Polynomial.resultant_taylor]

end Matrix

private theorem neg_one_zpow_mul_add_even (a : ℤ) (b c : ℕ) (hc : Even c) :
    (-1 : ℂ) ^ (((b + c : ℕ) : ℤ) * a) = (-1 : ℂ) ^ ((b : ℤ) * a) := by
  obtain ⟨k, hk⟩ := hc
  have he : Even ((c : ℤ) * a) := ⟨(k : ℤ) * a, by rw [hk, Nat.cast_add, add_mul]⟩
  rw [Nat.cast_add, add_mul, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), he.neg_one_zpow, mul_one]

private theorem sqrt_pow_of_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    Real.sqrt (a ^ k) = Real.sqrt a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ a, Real.sqrt_mul (pow_nonneg ha _), ih, pow_succ]

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier] {d m : ℕ}
  (b : Module.Basis (Fin d) F.Carrier E.Carrier)

local notation "TF" => F.canonicalTopologicalData
local notation "TE" => E.canonicalTopologicalData
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F.Carrier
local notation "absE" => LocalField.residueNormalizedAbsoluteValue E.Carrier

/-- In an unramified extension the normalized orders of `F` and `E` agree on `F`. -/
theorem ord_unramified_algebraMap_eq
    (he : (TF).ramificationIndex = (TE).ramificationIndex) (x : F.Carrier) :
    (TE).ord (algebraMap F.Carrier E.Carrier x) = (TF).ord x := by
  have h := LocalClassField.ramificationIndex_mul_ord_relative_algebraMap F E TF TE x
  rw [← he] at h
  apply mul_left_cancel₀ (show ((TF).ramificationIndex : ℤ) ≠ 0 by
    exact_mod_cast (TF).ramificationIndex_pos.ne')
  exact h

/-- Central scaling: multiplying by `a ∈ F^×` multiplies the transfer factor by
`(-1)^(m(d-1) ord a)`. -/
theorem inductionTransferFactor_scalar_algebraMap
    (he : (TF).ramificationIndex = (TE).ramificationIndex)
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (hσ : IsCyclicAlgebra σ d)
    (κ : F.Carrierˣ →* Circle) (hκ : κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier)
    (e : E.Carrier) (heU : absE e = 1) (heSig : σ e = (-1) ^ (m * (d - 1)) * e)
    (a : F.Carrierˣ) (γ : GeneralLinear m E.Carrier)
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) :
    inductionTransferFactor b κ σ e
      (GeneralLinear.scalar (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom a) * γ) =
      (-1 : ℂ) ^ (((m * (d - 1) : ℕ) : ℤ) * (TF).ord (a : F.Carrier)) *
        inductionTransferFactor b κ σ e γ := by
  have : CharZero E.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) E.Carrier).injective
  let aE := Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom a
  let γ' := GeneralLinear.scalar aE * γ
  let n := (TF).ord (a : F.Carrier)
  have hRe : restrictionEmbedding b m γ' = GeneralLinear.scalar a * restrictionEmbedding b m γ := by
    change restrictionEmbedding b m (GeneralLinear.scalar aE * γ) = _
    rw [map_mul, show restrictionEmbedding b m (GeneralLinear.scalar aE) = GeneralLinear.scalar a
      from restrictionEmbedding_fieldScalar b m a]
  have hγ' : IsRegularSemisimple (restrictionEmbedding b m γ') :=
    hRe.symm ▸ isRegularSemisimple_scalar_mul hγ a
  have hOne : inductionTransferFactorOne b γ' = inductionTransferFactorOne b γ := by
    have hG := weylDiscriminant_center_mul (GeneralLinear.scalarToCenter a)
      (restrictionEmbedding b m γ)
    have hH := weylDiscriminant_center_mul (GeneralLinear.scalarToCenter aE) γ
    change weylDiscriminant (GeneralLinear.scalar a * restrictionEmbedding b m γ) = _ at hG
    change weylDiscriminant γ' = _ at hH
    simp only [inductionTransferFactorOne, hRe, hG, hH]
  let sign := (-1 : ℂ) ^ (((m * (d - 1) : ℕ) : ℤ) * n)
  have hSign : inductionTransferFactorTwo κ σ d e γ' =
      sign * inductionTransferFactorTwo κ σ d e γ := by
    obtain ⟨hOdd, hEven⟩ := cyclicInductionSign p F E he d m b σ hσ κ hκ e heU heSig γ hγ
    obtain ⟨hOdd', hEven'⟩ := cyclicInductionSign p F E he d m b σ hσ κ hκ e heU heSig γ' hγ'
    let k := d / 2
    have hDecomp := Nat.mod_add_div d 2
    by_cases hEvenD : d % 2 = 0
    · have hd : d = 2 * k := by dsimp only [k]; omega
      have hk : 0 < k := by have := hσ.pos; omega
      let τ := σ ^ k
      let y := entrywiseAut τ m γ
      let R := charpolyResultant γ y
      have hR : R ≠ 0 := charpolyResultant_order_two_ne_zero b hσ γ hγ k hd
      have hR' : charpolyResultant γ' (entrywiseAut τ m γ') = (aE : E.Carrier) ^ (m * m) * R := by
        change charpolyResultant (GeneralLinear.scalar aE * γ)
          (entrywiseAut τ m (GeneralLinear.scalar aE * γ)) = _
        rw [map_mul, show entrywiseAut τ m (GeneralLinear.scalar aE) = GeneralLinear.scalar aE
          from entrywiseAut_fieldScalar τ m a]
        exact charpolyResultant_scalar_mul aE γ y
      have hOrdA : (TE).ord (aE : E.Carrier) = n := ord_unramified_algebraMap_eq F E he _
      have hOrd : (TE).ord (charpolyResultant γ' (entrywiseAut τ m γ')) =
          ((m * m : ℕ) : ℤ) * n + (TE).ord R := by
        rw [hR', (TE).ord_mul (pow_ne_zero _ aE.ne_zero) hR,
          ← zpow_natCast (aE : E.Carrier) (m * m), (TE).ord_zpow, hOrdA]
      have hSq : m * m = m + m * (m - 1) := by
        cases m with
        | zero => simp
        | succ l =>
          change (l + 1) * (l + 1) = l + 1 + (l + 1) * l
          ring
      have hOrdSign : (-1 : ℂ) ^ (((m * m : ℕ) : ℤ) * n) = sign := by
        have hs : d - 1 = 1 + 2 * (k - 1) := by omega
        have hm : m * (d - 1) = m + m * (2 * (k - 1)) := by rw [hs, Nat.mul_add, Nat.mul_one]
        unfold sign
        rw [hSq, hm, neg_one_zpow_mul_add_even n _ _ (Nat.even_mul_pred_self m),
          neg_one_zpow_mul_add_even n _ _
            ((show Even (2 * (k - 1)) from ⟨_, two_mul _⟩).mul_left m)]
      rw [hEven' k hd, hEven k hd, hOrd, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), hOrdSign]
    · have hd : d = 2 * k + 1 := by dsimp only [k]; omega
      have hs : m * (d - 1) = 2 * (m * k) := by rw [hd, Nat.add_sub_cancel]; ring
      have hOneSign : sign = 1 := by
        have heven : Even (m * (d - 1)) := ⟨_, hs.trans (two_mul _)⟩
        simpa [sign] using neg_one_zpow_mul_add_even n 0 _ heven
      rw [hOdd' k hd, hOdd k hd, hOneSign, one_mul]
  change inductionTransferFactor b κ σ e γ' = sign * inductionTransferFactor b κ σ e γ
  simp only [inductionTransferFactor, hOne, hSign]
  ring

/-- Additive shift: if `η = γ + c` with `c ∈ F` and `|det η|_E = 1`, the transfer factor is
multiplied by `|det γ|_E^{(md-m)/2}`. -/
theorem inductionTransferFactor_add_scalar_of_unit_det
    (hd : 0 < d) (κ : F.Carrierˣ →* Circle)
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (e : E.Carrier)
    (γ η : GeneralLinear m E.Carrier) (c : F.Carrier)
    (hη : η.val = γ.val + Matrix.scalar (Fin m) (algebraMap F.Carrier E.Carrier c))
    (hγ : IsRegularSemisimple γ) (hG : IsRegularSemisimple (restrictionEmbedding b m γ))
    (hDet : absE η.val.det = 1) :
    inductionTransferFactor b κ σ e η =
      (((Real.sqrt (absE γ.val.det)) ^ (m * d - m) : ℝ) : ℂ) *
        inductionTransferFactor b κ σ e γ := by
  let g := restrictionEmbedding b m γ
  let t := restrictionEmbedding b m η
  let a := absE γ.val.det
  have hNorm (x : E.Carrier) : absF (Algebra.norm F.Carrier x) = absE x := by
    rw [F.canonicalTopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs,
      E.canonicalTopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs]
    exact LocalClassField.normalizedAbs_relative_norm F E _ _ x
  have hDetNorm (x : GeneralLinear m E.Carrier) :
      absF (restrictionEmbedding b m x).val.det = absE x.val.det := by
    change absF (restrictionMatrixAlgHom b m x.val).det = _
    rw [det_restrictionMatrixAlgHom, hNorm]
  have hShift : t.val = g.val + Matrix.scalar (Fin (m * d)) c :=
    restrictionEmbedding_val_of_add_scalar b hη
  have hWG := congrArg (fun x => absF x) (weylDiscriminant_mul_det_pow_eq_of_add_scalar hShift hG)
  have hWH := congrArg (fun x => absE x) (weylDiscriminant_mul_det_pow_eq_of_add_scalar hη hγ)
  change absF (weylDiscriminant t * t.val.det ^ (m * d - 1)) =
    absF (weylDiscriminant g * g.val.det ^ (m * d - 1)) at hWG
  change absE (weylDiscriminant η * η.val.det ^ (m - 1)) =
    absE (weylDiscriminant γ * γ.val.det ^ (m - 1)) at hWH
  have hDetT : absF t.val.det = 1 := (hDetNorm η).trans hDet
  have hDetG : absF g.val.det = a := hDetNorm γ
  rw [map_mul, map_mul, map_pow, map_pow, hDetT, hDetG, one_pow, mul_one] at hWG
  rw [map_mul, map_mul, map_pow, map_pow, hDet, one_pow, mul_one] at hWH
  have ha : 0 < a := (absE).pos_iff.mpr γ.det_ne_zero
  have hD : weylDiscriminant γ ≠ 0 := by
    have h := det_ordinaryWeylDifferential γ hγ
    exact h.2 ▸ h.1.ne_zero
  have hS : Real.sqrt (absE (weylDiscriminant γ)) ≠ 0 :=
    (Real.sqrt_pos.mpr ((absE).pos_iff.mpr hD)).ne'
  have hA : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hle : m ≤ m * d := by
    calc
      m = m * 1 := (Nat.mul_one _).symm
      _ ≤ m * d := Nat.mul_le_mul_left m hd
  have hExp : m * d - 1 = (m - 1) + (m * d - m) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · generalize m * d = P at hle ⊢
      omega
  have hOne : inductionTransferFactorOne b η =
      (Real.sqrt a) ^ (m * d - m) * inductionTransferFactorOne b γ := by
    change Real.sqrt (absF (weylDiscriminant t)) /
        Real.sqrt (absF (Algebra.norm F.Carrier (weylDiscriminant η))) =
      (Real.sqrt a) ^ (m * d - m) *
        (Real.sqrt (absF (weylDiscriminant g)) /
          Real.sqrt (absF (Algebra.norm F.Carrier (weylDiscriminant γ))))
    rw [hNorm, hNorm, hWG, hWH, Real.sqrt_mul ((absF).nonneg _), Real.sqrt_mul ((absE).nonneg _),
      sqrt_pow_of_nonneg ha.le, sqrt_pow_of_nonneg ha.le, hExp, pow_add]
    field_simp [hS, hA]
  have hEntrywise (i : Fin d) :
      (entrywiseAut (σ ^ i.val) m η).val = (entrywiseAut (σ ^ i.val) m γ).val +
        Matrix.scalar (Fin m) (algebraMap F.Carrier E.Carrier c) := by
    ext j k
    simp only [entrywiseAut_apply_apply, hη, Matrix.add_apply, map_add]
    congr 1
    by_cases hjk : j = k
    · subst k
      simp [Matrix.scalar_apply, AlgEquiv.commutes]
    · simp [Matrix.scalar_apply, hjk]
  have hR : cyclicResultantProduct σ d η = cyclicResultantProduct σ d γ := by
    unfold cyclicResultantProduct
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    exact charpolyResultant_eq_of_add_scalar (hEntrywise i) (hEntrywise j)
  have hTwo : inductionTransferFactorTwo κ σ d e η = inductionTransferFactorTwo κ σ d e γ := by
    unfold inductionTransferFactorTwo
    rw [hR]
  rw [inductionTransferFactor, hOne, hTwo, Complex.ofReal_mul, mul_assoc]
  rfl

/-- Waldspurger VII 6 in transfer-factor form: for `a ∈ F^×` and `x` with `|det(1 + x)|_E = 1`,
`Δ(a(1 + x)) = (-1)^(m(d-1) ord a) |det x|_E^{(md-m)/2} Δ(x)`. -/
theorem inductionTransferFactor_scalar_mul_one_add
    (he : (TF).ramificationIndex = (TE).ramificationIndex)
    (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (hσ : IsCyclicAlgebra σ d)
    (κ : F.Carrierˣ →* Circle) (hκ : κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier)
    (e : E.Carrier) (heU : absE e = 1) (heSig : σ e = (-1) ^ (m * (d - 1)) * e)
    (a : F.Carrierˣ) (x z : GeneralLinear m E.Carrier) (hz : z.val = x.val + 1)
    (hx : IsRegularSemisimple (restrictionEmbedding b m x)) (hDet : absE z.val.det = 1) :
    inductionTransferFactor b κ σ e
      (GeneralLinear.scalar (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom a) * z) =
      (-1 : ℂ) ^ (((m * (d - 1) : ℕ) : ℤ) * (TF).ord (a : F.Carrier)) *
        ((((Real.sqrt (absE x.val.det)) ^ (m * d - m) : ℝ) : ℂ) *
          inductionTransferFactor b κ σ e x) := by
  have hz' : z.val = x.val + Matrix.scalar (Fin m) (algebraMap F.Carrier E.Carrier 1) := by
    rw [hz, map_one, map_one]
  have hzG : IsRegularSemisimple (restrictionEmbedding b m z) :=
    isRegularSemisimple_of_add_scalar (restrictionEmbedding_val_of_add_scalar b hz') hx
  rw [inductionTransferFactor_scalar_algebraMap F E b he σ hσ κ hκ e heU heSig a z hzG,
    inductionTransferFactor_add_scalar_of_unit_det F E b hσ.pos κ σ e x z 1 hz'
      (isRegularSemisimple_of_regular_restriction b hσ hx) hx hDet]

/-- The transfer factor of cyclic unramified induction under central scaling, under additive
shift by a base-field scalar with unit-determinant result, and under the combination
`a(1 + x)` of Waldspurger's lemma VII 6. -/
def CyclicInductionTransferFactorShiftStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier],
    F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex →
    ∀ (d m : ℕ) (b : Module.Basis (Fin d) F.Carrier E.Carrier)
      (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier), IsCyclicAlgebra σ d →
    ∀ (κ : F.Carrierˣ →* Circle), κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
    ∀ (e : E.Carrier), LocalField.residueNormalizedAbsoluteValue E.Carrier e = 1 →
      σ e = (-1) ^ (m * (d - 1)) * e →
      (∀ (a : F.Carrierˣ) (γ : GeneralLinear m E.Carrier),
        IsRegularSemisimple (restrictionEmbedding b m γ) →
        inductionTransferFactor b κ σ e
          (GeneralLinear.scalar (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom a) * γ) =
          (-1 : ℂ) ^ (((m * (d - 1) : ℕ) : ℤ) * F.canonicalTopologicalData.ord (a : F.Carrier)) *
            inductionTransferFactor b κ σ e γ) ∧
      (∀ (γ η : GeneralLinear m E.Carrier) (c : F.Carrier),
        η.val = γ.val + Matrix.scalar (Fin m) (algebraMap F.Carrier E.Carrier c) →
        IsRegularSemisimple (restrictionEmbedding b m γ) →
        LocalField.residueNormalizedAbsoluteValue E.Carrier η.val.det = 1 →
        inductionTransferFactor b κ σ e η =
          (((Real.sqrt (LocalField.residueNormalizedAbsoluteValue E.Carrier γ.val.det)) ^
            (m * d - m) : ℝ) : ℂ) * inductionTransferFactor b κ σ e γ) ∧
      (∀ (a : F.Carrierˣ) (x z : GeneralLinear m E.Carrier),
        z.val = x.val + 1 →
        IsRegularSemisimple (restrictionEmbedding b m x) →
        LocalField.residueNormalizedAbsoluteValue E.Carrier z.val.det = 1 →
        inductionTransferFactor b κ σ e
          (GeneralLinear.scalar (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom a) * z) =
          (-1 : ℂ) ^ (((m * (d - 1) : ℕ) : ℤ) * F.canonicalTopologicalData.ord (a : F.Carrier)) *
            ((((Real.sqrt (LocalField.residueNormalizedAbsoluteValue E.Carrier x.val.det)) ^
              (m * d - m) : ℝ) : ℂ) * inductionTransferFactor b κ σ e x))

theorem cyclicInductionTransferFactorShift :
    CyclicInductionTransferFactorShiftStatement.{u, v} := by
  intro p _ F E _ _ _ he d m b σ hσ κ hκ e heU heSig
  refine ⟨fun a γ hγ => ?_, fun γ η c hη hγ hDet => ?_, fun a x z hz hx hDet => ?_⟩
  · exact inductionTransferFactor_scalar_algebraMap F E b he σ hσ κ hκ e heU heSig a γ hγ
  · exact inductionTransferFactor_add_scalar_of_unit_det F E b hσ.pos κ σ e γ η c hη
      (isRegularSemisimple_of_regular_restriction b hσ hγ) hγ hDet
  · exact inductionTransferFactor_scalar_mul_one_add F E b he σ hσ κ hκ e heU heSig a x z hz hx
      hDet

end Langlands.BaseChange
