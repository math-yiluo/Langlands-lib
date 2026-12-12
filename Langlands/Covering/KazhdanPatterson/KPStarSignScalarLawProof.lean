import Langlands.Covering.KazhdanPatterson.KPStarSignScaleRoots
import Langlands.Covering.KazhdanPatterson.KPEvenStarScalar
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralConjugation
import Langlands.BaseChange.AuxiliaryTransferInvariance
import Langlands.BaseChange.WeylTorusConjugatorHeight
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Root field norms and the scalar law for the quadratic star sign
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.Polynomial UniqueFactorizationMonoid LocalClassField
open GeneralLinear (determinant scalar)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open Classical

section Norms

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [IsAlgClosed E]

private theorem adjoinRoot_norm_eq_prod_aroots (P : F[X]) [hP : Fact (Irreducible P)]
    (u : AdjoinRoot P) (f : E → E)
    (hf : ∀ τ : AdjoinRoot P →ₐ[F] E, τ u = f (τ (AdjoinRoot.root P))) :
    algebraMap F E (Algebra.norm F u) = ((P.aroots E).map f).prod := by
  classical
  let pb := AdjoinRoot.powerBasis hP.out.ne_zero
  let : FiniteDimensional F (AdjoinRoot P) := pb.finite
  let e := AdjoinRoot.equiv E F P hP.out.ne_zero
  rw [Algebra.norm_eq_prod_embeddings _ _ u,
    Fintype.prod_equiv e (fun τ => τ u) (fun x => f x.val)]
  · rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots hP.out.separable.map)]
    intro x
    rfl
  · intro τ
    rw [hf]
    congr 1

omit [CharZero F] [IsAlgClosed E] in
private theorem aroots_eq_bind_normalizedFactors {χ : F[X]} (hχ : χ.Monic) :
    χ.aroots E = (normalizedFactors χ).bind (fun P => P.aroots E) := by
  let s := normalizedFactors χ
  have hp : s.prod = χ := (prod_normalizedFactors_eq hχ.ne_zero).trans hχ.normalize_eq_self
  change (χ.map (algebraMap F E)).roots = s.bind (fun P => (P.map (algebraMap F E)).roots)
  rw [← hp, Polynomial.map_multiset_prod, roots_multiset_prod, Multiset.bind_map]
  intro h
  obtain ⟨P, hP, hP0⟩ := Multiset.mem_map.mp h
  exact (prime_of_normalized_factor _ hP).ne_zero ((Polynomial.map_eq_zero_iff
    (algebraMap F E).injective).mp hP0)

omit [CharZero F] [IsAlgClosed E] in
private theorem map_kpStarSecondEntry {L : Type} [Field L] [Algebra F L]
    (r : ℕ) (χ : F[X]) (τ : L →ₐ[F] E) (x : L) :
    τ (kpStarSecondEntry r χ x) = kpStarSecondEntry r χ (τ x) := by
  simp only [kpStarSecondEntry, map_div₀, map_mul, map_pow, map_neg, map_one, map_ofNat,
    ← aeval_algHom_apply]

private theorem adjoinRoot_starEntries_ne {r : ℕ} {χ P : F[X]} (hχ : χ.Monic)
    (hP : P ∈ normalizedFactors χ)
    (hnz : ∀ x ∈ χ.aroots E, x ≠ 0 ∧ kpStarSecondEntry r χ x ≠ 0) :
    (AdjoinRoot.root P ≠ 0) ∧
      (letI : Fact (Irreducible P) := ⟨(prime_of_normalized_factor _ hP).irreducible⟩
       kpStarSecondEntry r χ (AdjoinRoot.root P) ≠ 0) := by
  let hPirr := (prime_of_normalized_factor _ hP).irreducible
  let : Fact (Irreducible P) := ⟨hPirr⟩
  let : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hPirr.ne_zero).finite
  let τ : AdjoinRoot P →ₐ[F] E := IsAlgClosed.lift
  let x := AdjoinRoot.root P
  have hx : τ x ∈ χ.aroots E := by
    rw [aroots_eq_bind_normalizedFactors hχ]
    exact Multiset.mem_bind.mpr ⟨P, hP, mem_aroots.mpr
      ⟨hPirr.ne_zero, AdjoinRoot.aeval_algHom_eq_zero P τ⟩⟩
  have h := hnz _ hx
  refine ⟨fun hz => h.1 (by rw [show x = 0 from hz, map_zero]), ?_⟩
  change kpStarSecondEntry r χ x ≠ 0
  intro hz
  exact h.2 (by rw [← map_kpStarSecondEntry r χ τ x, hz, map_zero])

private theorem map_kpStarFactorNorms {r : ℕ} {χ P : F[X]} (hχ : χ.Monic)
    (hP : P ∈ normalizedFactors χ)
    (hnz : ∀ x ∈ χ.aroots E, x ≠ 0 ∧ kpStarSecondEntry r χ x ≠ 0) :
    algebraMap F E ((kpStarFactorNorms r χ P).1 : F) = (P.aroots E).prod ∧
      algebraMap F E ((kpStarFactorNorms r χ P).2 : F) =
        ((P.aroots E).map (kpStarSecondEntry r χ)).prod := by
  classical
  let hirr := (prime_of_normalized_factor _ hP).irreducible
  let : Fact (Irreducible P) := ⟨hirr⟩
  let : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  let x := AdjoinRoot.root P
  let y := kpStarSecondEntry r χ x
  have hxy := adjoinRoot_starEntries_ne hχ hP hnz
  have hxy' : x ≠ 0 ∧ y ≠ 0 := hxy
  have hNorms : kpStarFactorNorms r χ P =
      (normUnits F (AdjoinRoot P) (Units.mk0 x hxy'.1),
        normUnits F (AdjoinRoot P) (Units.mk0 y hxy'.2)) := by
    rw [kpStarFactorNorms, dite_eq_left hirr]
    exact dite_eq_left (show AdjoinRoot.root P ≠ 0 ∧ _ from hxy')
  rw [hNorms]
  change algebraMap F E (Algebra.norm F x) = (P.aroots E).prod ∧
    algebraMap F E (Algebra.norm F y) = _
  refine ⟨?_, adjoinRoot_norm_eq_prod_aroots P y _ (fun τ => map_kpStarSecondEntry r χ τ x)⟩
  simpa only [Multiset.map_id] using adjoinRoot_norm_eq_prod_aroots P x id (fun _ => rfl)

private theorem map_prod_kpStarFactorNorms {r : ℕ} {χ : F[X]} (hχ : χ.Monic)
    (hnz : ∀ x ∈ χ.aroots E, x ≠ 0 ∧ kpStarSecondEntry r χ x ≠ 0) :
    algebraMap F E (↑(((normalizedFactors χ).map (fun P => (kpStarFactorNorms r χ P).1)).prod)
        : F) = (χ.aroots E).prod ∧
      algebraMap F E (↑(((normalizedFactors χ).map (fun P => (kpStarFactorNorms r χ P).2)).prod)
        : F) = ((χ.aroots E).map (kpStarSecondEntry r χ)).prod := by
  let φ : Fˣ →* E := (algebraMap F E).toMonoidHom.comp (Units.coeHom F)
  rw [aroots_eq_bind_normalizedFactors hχ, Multiset.map_bind]
  simp only [Multiset.prod_bind]
  constructor
  · change φ _ = _
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun P hP => (map_kpStarFactorNorms hχ hP hnz).1
  · change φ _ = _
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun P hP => (map_kpStarFactorNorms hχ hP hnz).2

end Norms

section Eigenvalues

variable {F E : Type} [Field F] [Field E] [Algebra F E] {r n : ℕ}

private theorem exists_diagonalUnits_with_nonzero_sums [IsAlgClosed E] (g : GeneralLinear r F)
    (he : Even n) (hreg : JacquetLanglands.IsRegularSemisimple (g ^ n)) :
    ∃ (h : GeneralLinear r E) (d : Fin r → Eˣ),
      h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F E) g * h = diagonalUnits d ∧
      ∀ i j, i ≠ j → (d i : E) + (d j : E) ≠ 0 := by
  classical
  let φ : GeneralLinear r F →* GeneralLinear r E :=
    Matrix.GeneralLinearGroup.map (algebraMap F E)
  let A := (φ (g ^ n)).val
  have hsep : A.charpoly.Separable := by
    change ((g ^ n).val.map (algebraMap F E)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hreg.map
  obtain ⟨w, d, hd, hw⟩ :=
    BaseChange.WeylTorus.exists_mul_eq_diagonal_mul A hsep (IsAlgClosed.splits _)
  let b := w * φ g * w⁻¹
  have hbpow : (b ^ n).val = Matrix.diagonal d := by
    rw [show b ^ n = w * φ (g ^ n) * w⁻¹ by
      rw [map_pow φ]
      exact conj_pow (a := w) (b := φ g) (i := n)]
    change w.val * A * w⁻¹.val = Matrix.diagonal d
    rw [hw, mul_assoc, Units.mul_inv, mul_one]
  have hcomm : b.val * Matrix.diagonal d = Matrix.diagonal d * b.val := by
    rw [← hbpow]
    exact congrArg Units.val ((Commute.refl b).pow_right n).eq
  have hdiag : b.val = Matrix.diagonal b.val.diag :=
    BaseChange.WeylTorus.eq_diagonal_of_commute_diagonal hd hcomm
  obtain ⟨a, ha⟩ := Matrix.isUnit_diagonal.mp (hdiag ▸ b.isUnit)
  let u (i : Fin r) := Units.map (Pi.evalMonoidHom (fun _ : Fin r => E) i) a
  have hbu : b.val = Matrix.diagonal (fun i => (u i : E)) :=
    hdiag.trans (congrArg Matrix.diagonal ha.symm)
  have hu (i : Fin r) : (u i : E) ^ n = d i := by
    rw [Units.val_pow_eq_pow_val, hbu, Matrix.diagonal_pow] at hbpow
    simpa only [Matrix.diagonal_apply_eq, Pi.pow_apply] using congrArg (fun M => M i i) hbpow
  refine ⟨w⁻¹, u, Units.ext (by simpa only [inv_inv, diagonalUnits_val] using hbu), ?_⟩
  intro i j hij hsum
  apply hij (hd ?_)
  rw [← hu i, ← hu j, eq_neg_of_add_eq_zero_left hsum, he.neg_pow]

omit [Algebra F E] in
private theorem map_kpRootSumDiscriminant (φ : F →+* E)
    (g : Matrix (Fin r) (Fin r) F) :
    φ (kpRootSumDiscriminant g) = kpRootSumDiscriminant (g.map φ) := by
  rw [kpRootSumDiscriminant, kpRootSumDiscriminant, RingHom.map_det]
  congr 1
  ext p q
  change φ (kpSkewDerivationMatrix g p q) = _
  simp only [kpSkewDerivationMatrix, Matrix.map_apply]
  split_ifs <;> simp

private theorem prod_pairwise_sums (d : Fin r → E) :
    (∏ i : Fin r, ∏ j : Fin r, if i = j then 1 else d i + d j) =
      (∏ p : KPIndexPair r, (d p.1.1 + d p.1.2)) ^ 2 := by
  classical
  let f (p : Fin r × Fin r) := d p.1 + d p.2
  have hswap :
      (∏ p : Fin r × Fin r, if p.2 < p.1 then f p else 1) =
        ∏ p : Fin r × Fin r, if p.1 < p.2 then f p else 1 :=
    Fintype.prod_equiv (Equiv.prodComm _ _) _ _ fun p => by simp [f, add_comm]
  rw [← Fintype.prod_prod_type']
  calc
    _ = ∏ p : Fin r × Fin r,
        (if p.1 < p.2 then f p else 1) * (if p.2 < p.1 then f p else 1) := by
      apply Finset.prod_congr rfl
      intro ⟨i, j⟩ _
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [f, hij, ne_of_lt hij, hij.asymm]
      · simp
      · simp [f, hji, ne_of_gt hji, hji.asymm]
    _ = _ := by
      rw [Finset.prod_mul_distrib, hswap, ← pow_two, ← Finset.prod_filter]
      congr 1
      exact Finset.prod_subtype _ (by simp) _

private theorem kpStarSecondEntry_of_split [NeZero (2 : E)] (χ : F[X])
    (d : Fin r → Eˣ) (hχ : χ.map (algebraMap F E) = ∏ j, (X - C (d j : E))) (i : Fin r) :
    kpStarSecondEntry r χ (d i : E) = ∏ j, if i = j then 1 else (d i : E) + (d j : E) := by
  classical
  rw [kpStarSecondEntry, aeval_def, eval₂_eq_eval_map, hχ, eval_prod]
  have hEntry (j : Fin r) : eval (-(d i : E)) (X - C (d j : E)) =
      -((d i : E) + (d j : E)) := by simp; ring
  simp_rw [hEntry]
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← mul_pow,
    show (-1 : E) * (-1) = 1 by norm_num, one_pow, one_mul]
  apply (div_eq_iff (mul_ne_zero two_ne_zero (d i).ne_zero)).2
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (d i : E) + (d j : E))
      (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => if i = j then 1 else (d i : E) + (d j : E))
      (Finset.mem_univ i)]
  rw [← two_mul, ite_eq_left rfl, one_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.mem_erase.mp hj).1.symm).symm

private theorem kpStarFactorNorms_of_regular_pow [CharZero F] [IsAlgClosed E]
    (g : GeneralLinear r F) (he : Even n) (hreg : JacquetLanglands.IsRegularSemisimple (g ^ n)) :
    let χ := g.val.charpoly
    let R := kpRootSumDiscriminant g.val
    let s := normalizedFactors χ
    ∃ hR : R ≠ 0, (∀ x ∈ χ.aroots E, x ≠ 0 ∧ kpStarSecondEntry r χ x ≠ 0) ∧
      (s.map (fun P => (kpStarFactorNorms r χ P).1)).prod = determinant g ∧
      (s.map (fun P => (kpStarFactorNorms r χ P).2)).prod = Units.mk0 R hR ^ 2 := by
  let χ := g.val.charpoly
  let R := kpRootSumDiscriminant g.val
  let s := normalizedFactors χ
  let φ : GeneralLinear r F →* GeneralLinear r E :=
    Matrix.GeneralLinearGroup.map (algebraMap F E)
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let : NeZero (2 : E) := ⟨two_ne_zero⟩
  obtain ⟨h, d, hd, hsum⟩ := exists_diagonalUnits_with_nonzero_sums (E := E) g he hreg
  have hχ : χ.map (algebraMap F E) = ∏ j, (X - C (d j : E)) := by
    dsimp only [χ]
    rw [← Matrix.charpoly_map]
    change (φ g).val.charpoly = _
    rw [← BaseChange.charpoly_conj h, hd, diagonalUnits_val, Matrix.charpoly_diagonal]
  have hRoots : χ.aroots E = Finset.univ.val.map (fun j => (d j : E)) := by
    change (χ.map (algebraMap F E)).roots = _
    rw [hχ, Finset.prod_eq_multiset_prod]
    change ((Finset.univ.val.map ((fun x : E => X - C x) ∘ fun j => (d j : E))).prod).roots = _
    rw [← Multiset.map_map, roots_multiset_prod_X_sub_C]
  have hNonzero : ∀ x ∈ χ.aroots E, x ≠ 0 ∧ kpStarSecondEntry r χ x ≠ 0 := by
    intro x hx
    rw [hRoots] at hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    refine ⟨(d i).ne_zero, ?_⟩
    rw [kpStarSecondEntry_of_split χ d hχ]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    split_ifs with hij
    · exact one_ne_zero
    · exact hsum i j hij
  have hRprod : algebraMap F E R = ∏ p : KPIndexPair r, ((d p.1.1 : E) + d p.1.2) := by
    dsimp only [R]
    rw [map_kpRootSumDiscriminant]
    change kpRootSumDiscriminant (φ g).val = _
    rw [← kpRootSumDiscriminant_conj h, hd, diagonalUnits_val, kpRootSumDiscriminant_diagonal]
  have hR : R ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hRprod
    exact (Finset.prod_ne_zero_iff.mpr (fun p _ => hsum _ _ (ne_of_lt p.2))) hRprod.symm
  have hDet : algebraMap F E (determinant g : F) = ∏ j, (d j : E) := by
    change algebraMap F E g.val.det = _
    rw [RingHom.map_det]
    change (φ g).val.det = _
    rw [← Matrix.det_units_conj' h]
    change (h⁻¹ * φ g * h).val.det = _
    rw [hd, diagonalUnits_val, Matrix.det_diagonal]
  obtain ⟨hFirst, hSecond⟩ := map_prod_kpStarFactorNorms (Matrix.charpoly_monic g.val) hNonzero
  rw [hRoots, ← Finset.prod_eq_multiset_prod] at hFirst
  rw [hRoots, Multiset.map_map, ← Finset.prod_eq_multiset_prod] at hSecond
  simp only [Function.comp_apply] at hSecond
  refine ⟨hR, hNonzero, Units.ext ((algebraMap F E).injective (hFirst.trans hDet.symm)), ?_⟩
  apply Units.ext
  apply (algebraMap F E).injective
  rw [hSecond, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, hRprod]
  rw [← prod_pairwise_sums (fun j => (d j : E))]
  exact Finset.prod_congr rfl fun i _ => kpStarSecondEntry_of_split χ d hχ i

end Eigenvalues

section ScalarLaw

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [NeZero (2 : F)] {r n : ℕ}

omit [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [NeZero (2 : F)] in
private theorem kpRootSumDiscriminant_smul (a : F) (g : Matrix (Fin r) (Fin r) F) :
    kpRootSumDiscriminant (a • g) = a ^ Fintype.card (KPIndexPair r) * kpRootSumDiscriminant g := by
  have h : kpSkewDerivationMatrix (a • g) = a • kpSkewDerivationMatrix g := by
    ext p q
    simp only [kpSkewDerivationMatrix, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [kpRootSumDiscriminant, kpRootSumDiscriminant, h, Matrix.det_smul]

omit [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [NeZero (2 : F)] in
private theorem prod_scalar_pow (s : Multiset ℕ) (a : Fˣ) :
    (s.map (fun k => a ^ k)).prod = a ^ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons k s ih => rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, pow_add]

/-- The quadratic star sign obeys the scalar law at matrices with regular even power. -/
def KPStarSignScalarLawOnRegularPowers (F : Type) [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero (2 : F)] (r n : ℕ) : Prop :=
  ∀ (g : GeneralLinear r F), Even n → JacquetLanglands.IsRegularSemisimple (g ^ n) →
    ∀ a : Fˣ, KPStarSignScalarLaw a g

theorem kpStarSignScalarLaw_of_regular_pow : KPStarSignScalarLawOnRegularPowers F r n := by
  intro g he hreg a
  classical
  by_cases hr : 0 < r
  swap
  · have hr0 : r = 0 := by omega
    subst r
    have hDet0 : determinant g = 1 := Units.ext (by
      change g.val.det = 1
      exact Matrix.det_isEmpty)
    simp [KPStarSignScalarLaw, kpStarSign, Matrix.charpoly_isEmpty, kpRootSumDiscriminant, hDet0]
  let E := AlgebraicClosure F
  let χ := g.val.charpoly
  let R := kpRootSumDiscriminant g.val
  let s := normalizedFactors χ
  let k := Fintype.card (KPIndexPair r)
  have hχ : χ.Monic := Matrix.charpoly_monic _
  have hdeg : χ.natDegree = r := (Matrix.charpoly_natDegree_eq_dim _).trans (Fintype.card_fin r)
  have hchar : (scalar a * g).val.charpoly = χ.scaleRoots (a : F) := by
    rw [BaseChange.AuxiliaryTransfer.scalar_mul_val,
      BaseChange.AuxiliaryTransfer.charpoly_smul_eq_scaleRoots a.ne_zero]
  obtain ⟨hR, hNonzero, hFirst, hSecond⟩ := kpStarFactorNorms_of_regular_pow (E := E) g he hreg
  let χa := χ.scaleRoots (a : F)
  let Ru := Units.mk0 R hR
  have hprod :
      ((normalizedFactors χa).map (kpStarSignFactor r χa)).prod =
        (s.map (kpStarSignFactor r χ)).prod * hilbertSymbol F a (determinant g ^ (r - 1)) := by
    let x (P : F[X]) := (kpStarFactorNorms r χ P).1
    let y (P : F[X]) := (kpStarFactorNorms r χ P).2
    let p (P : F[X]) := x P ^ (r - 1) * y P * a ^ ((r - 1) * P.natDegree)
    have hP (P : F[X]) (hPs : P ∈ s) :
        kpStarSignFactor r χa (P.scaleRoots (a : F)) =
          kpStarSignFactor r χ P * hilbertSymbol F a (p P) := by
      have h := (Polynomial.mem_normalizedFactors_iff hχ.ne_zero).mp hPs
      have hxy := adjoinRoot_starEntries_ne hχ hPs hNonzero
      exact kpStarSignFactor_scaleRoots r χ P a hdeg hr h.1 h.2.1 hxy.1 hxy.2
    have hsum : (s.map (fun P => (r - 1) * P.natDegree)).sum = (r - 1) * r := by
      rw [Multiset.sum_map_mul_left, ← natDegree_multiset_prod_of_monic s
        (fun P hP => ((Polynomial.mem_normalizedFactors_iff hχ.ne_zero).mp hP).2.1),
        (prod_normalizedFactors_eq hχ.ne_zero).trans hχ.normalize_eq_self, hdeg]
    have haPow : (s.map (fun P => a ^ ((r - 1) * P.natDegree))).prod = a ^ (r * (r - 1)) := by
      change (s.map ((fun k : ℕ => a ^ k) ∘ fun P => (r - 1) * P.natDegree)).prod = _
      rw [← Multiset.map_map, prod_scalar_pow, hsum, Nat.mul_comm (r - 1) r]
    have hp : (s.map p).prod = determinant g ^ (r - 1) * Ru ^ 2 * a ^ (r * (r - 1)) := by
      dsimp only [p]
      rw [Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.prod_map_pow, hFirst, hSecond,
        haPow]
    rw [normalizedFactors_scaleRoots hχ a, Multiset.map_map]
    change (s.map (fun P => kpStarSignFactor r χa (P.scaleRoots (a : F)))).prod = _
    rw [Multiset.map_congr rfl hP, Multiset.prod_map_mul]
    change _ * (s.map (hilbertSymbol F a ∘ p)).prod = _
    rw [← Multiset.map_map (hilbertSymbol F a) p, ← map_multiset_prod (hilbertSymbol F a), hp]
    obtain ⟨j, hj⟩ := (Nat.even_mul_pred_self r).two_dvd
    rw [hj, Nat.mul_comm 2 j, pow_mul]
    simp only [map_mul, hilbertSymbol_sq_right, mul_one]
  have hRa : kpRootSumDiscriminant (scalar a * g).val = (a : F) ^ k * R := by
    rw [BaseChange.AuxiliaryTransfer.scalar_mul_val, kpRootSumDiscriminant_smul]
  have hRa0 : kpRootSumDiscriminant (scalar a * g).val ≠ 0 :=
    hRa.symm ▸ mul_ne_zero (pow_ne_zero _ a.ne_zero) hR
  have hRu : Units.mk0 (kpRootSumDiscriminant (scalar a * g).val) hRa0 = a ^ k * Ru :=
    Units.ext hRa
  have hsymbol : hilbertSymbol F (-1) (Units.mk0 (kpRootSumDiscriminant (scalar a * g).val) hRa0) =
      hilbertSymbol F (-1) Ru * hilbertSymbol F a ((-1) ^ k) := by
    rw [hRu, map_mul, map_pow, hilbertSymbol_comm (-1) a, map_pow, mul_comm]
  have hz : ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) := by omega
  unfold KPStarSignScalarLaw
  rw [hz, zpow_natCast]
  simp only [kpStarSign, hchar, dite_eq_left hR, dite_eq_left hRa0]
  change _ * _ = _ * _ * _
  rw [hprod, hsymbol, map_mul]
  ac_rfl

end ScalarLaw

end Langlands.KazhdanPatterson
