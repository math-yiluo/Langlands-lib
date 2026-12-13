import Langlands.Covering.KazhdanPatterson.KPEllipticStarScalarStatement
import Langlands.Covering.KazhdanPatterson.KPOddStarScalar
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralConjugation
import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair
import Langlands.BaseChange.WeylTorusConjugatorHeight
import Langlands.KTheory.HilbertNormResidueNormProof
import Langlands.ClassFieldTheory.Local.Artin.FiniteArtinNormalization

/-! # Scalar invariance of the corrected star lift at elliptic powers -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar determinant)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open LocalField LocalClassField KTheory _root_.Polynomial
open scoped commutatorElement IntermediateField

attribute [local instance] trivialCoefficientAction

namespace EllipticStar

variable {F : Type} [Field F] {r n : ℕ}

-- The n-th power of the eigenvalue has degree r and lies in the same field.
private theorem irreducible_of_power_root {L : Type} [Field L] [Algebra F L]
    (x : GeneralLinear r F) (hx : JacquetLanglands.IsRegularElliptic (x ^ n))
    (a : L) (ha : aeval a x.val.charpoly = 0)
    (han : aeval (a ^ n) (x ^ n).val.charpoly = 0) : Irreducible x.val.charpoly := by
  have hi : IsIntegral F a := ⟨_, Matrix.charpoly_monic _, ha⟩
  let := IntermediateField.adjoin.finiteDimensional hi
  let b : F⟮a⟯ := ⟨a, IntermediateField.mem_adjoin_simple_self F a⟩
  have he : (x ^ n).val.charpoly = minpoly F (b ^ n) := by
    apply minpoly.eq_of_irreducible_of_monic hx.2 _ (Matrix.charpoly_monic _)
    apply (show Function.Injective (IntermediateField.val F⟮a⟯) from Subtype.val_injective)
    rw [← aeval_algHom_apply, map_pow, map_zero]
    exact han
  have hdeg := minpoly.natDegree_le (A := F) (b ^ n)
  rw [← he, IntermediateField.adjoin.finrank hi, Matrix.charpoly_natDegree_eq_dim] at hdeg
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (Matrix.charpoly_monic _)
    (minpoly.dvd F a ha) (by rwa [Matrix.charpoly_natDegree_eq_dim])]
  exact minpoly.irreducible hi

private theorem diagonalize (x : GeneralLinear r F)
    (hx : JacquetLanglands.IsRegularElliptic (x ^ n)) :
    ∃ (h : GeneralLinear r (AlgebraicClosure F)) (d : Fin r → (AlgebraicClosure F)ˣ),
      h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F)) x * h =
        diagonalUnits d ∧ Function.Injective (d ^ n) := by
  classical
  let L := AlgebraicClosure F
  let φ : GeneralLinear r F →* GeneralLinear r L := Matrix.GeneralLinearGroup.map (algebraMap F L)
  let A := (φ (x ^ n)).val
  have hsep : A.charpoly.Separable := by
    change ((x ^ n).val.map (algebraMap F L)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hx.1.map
  obtain ⟨w, d, hd, hw⟩ := BaseChange.WeylTorus.exists_mul_eq_diagonal_mul _ hsep
    (IsAlgClosed.splits _)
  let b := w * φ x * w⁻¹
  have hbpow : (b ^ n).val = Matrix.diagonal d := by
    rw [show b ^ n = w * φ (x ^ n) * w⁻¹ by
      rw [map_pow φ]
      exact conj_pow (a := w) (b := φ x) (i := n)]
    change w.val * A * w⁻¹.val = Matrix.diagonal d
    rw [hw, mul_assoc, Units.mul_inv, mul_one]
  have hdiag : b.val = Matrix.diagonal b.val.diag := by
    apply BaseChange.WeylTorus.eq_diagonal_of_commute_diagonal hd
    rw [← hbpow]
    exact congrArg Units.val ((Commute.refl b).pow_right n).eq
  obtain ⟨a, ha⟩ := Matrix.isUnit_diagonal.mp (hdiag ▸ b.isUnit)
  let u (i : Fin r) := Units.map (Pi.evalMonoidHom (fun _ : Fin r => L) i) a
  have hu : b = diagonalUnits u := by
    apply Units.ext
    simp only [diagonalUnits_val, u, Units.coe_map, Pi.evalMonoidHom_apply]
    exact hdiag.trans (congrArg Matrix.diagonal ha.symm)
  refine ⟨w⁻¹, u, by rw [inv_inv]; exact hu, ?_⟩
  rw [hu, ← map_pow, diagonalUnits_val] at hbpow
  have hval : (fun i => ((u ^ n) i : L)) = d := Matrix.diagonal_injective hbpow
  intro i j hij
  apply hd
  rw [← hval]
  exact congrArg Units.val hij

private theorem mapped_charpoly {L : Type} [Field L] [Algebra F L]
    (x : GeneralLinear r F) (h : GeneralLinear r L) (d : Fin r → Lˣ)
    (hd : h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F L) x * h = diagonalUnits d) :
    x.val.charpoly.map (algebraMap F L) = ∏ j, (X - C (d j : L)) := by
  rw [← Matrix.charpoly_map]
  change (Matrix.GeneralLinearGroup.map (algebraMap F L) x).val.charpoly = _
  rw [← BaseChange.charpoly_conj h, hd, diagonalUnits_val, Matrix.charpoly_diagonal]

private theorem root_of_diagonal {L : Type} [Field L] [Algebra F L]
    (x : GeneralLinear r F) (h : GeneralLinear r L) (d : Fin r → Lˣ)
    (hd : h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F L) x * h = diagonalUnits d)
    (i : Fin r) : aeval (d i : L) x.val.charpoly = 0 := by
  rw [aeval_def, eval₂_eq_eval_map, mapped_charpoly x h d hd, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private theorem map_R {L : Type} [Field L] [Algebra F L] [NeZero (2 : L)]
    (x : GeneralLinear r F) (h : GeneralLinear r L) (d : Fin r → Lˣ)
    (hd : h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F L) x * h = diagonalUnits d) :
    algebraMap F L (kpRootSumDiscriminant x.val) =
      ∏ p : KPIndexPair r, ((d p.1.1 : L) + d p.1.2) := by
  have hmap : algebraMap F L (kpRootSumDiscriminant x.val) =
      kpRootSumDiscriminant (x.val.map (algebraMap F L)) := by
    rw [kpRootSumDiscriminant, kpRootSumDiscriminant, RingHom.map_det]
    congr 1
    ext p q
    change algebraMap F L (kpSkewDerivationMatrix x.val p q) = _
    simp only [kpSkewDerivationMatrix, Matrix.map_apply]
    split_ifs <;> simp
  rw [hmap]
  change kpRootSumDiscriminant (Matrix.GeneralLinearGroup.map (algebraMap F L) x).val = _
  rw [← kpRootSumDiscriminant_conj h, hd, diagonalUnits_val, kpRootSumDiscriminant_diagonal]

-- Second argument of the root-field symbol in kpStarSignFactor.
private def second (r : ℕ) {L : Type} [Field L] [Algebra F L] (p : F[X]) (a : L) : L :=
  (-1) ^ r * aeval (-a) p / (2 * a)

private theorem map_second {E L : Type} [Field E] [Field L] [Algebra F E] [Algebra F L]
    (e : E →ₐ[F] L) (p : F[X]) (a : E) :
    e (second r p a) = second r p (e a) := by
  unfold second
  rw [map_div₀, map_mul, map_pow, map_neg, map_one, ← aeval_algHom_apply, map_neg,
    map_mul, map_ofNat]

private theorem second_prod {L : Type} [Field L] [Algebra F L] [NeZero (2 : L)]
    (x : GeneralLinear r F) (h : GeneralLinear r L) (d : Fin r → Lˣ)
    (hd : h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F L) x * h = diagonalUnits d)
    (i : Fin r) : second r x.val.charpoly (d i : L) =
      ∏ j ∈ Finset.univ.erase i, ((d i : L) + d j) := by
  rw [second, aeval_def, eval₂_eq_eval_map, mapped_charpoly x h d hd, eval_prod]
  have he (j : Fin r) : (X - C (d j : L)).eval (-(d i : L)) = -((d i : L) + d j) := by
    simp; ring
  simp_rw [he]
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← mul_pow,
    show (-1 : L) * (-1) = 1 by norm_num, one_pow, one_mul,
    ← Finset.mul_prod_erase Finset.univ (fun j => (d i : L) + d j) (Finset.mem_univ i),
    ← two_mul, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero (d i).ne_zero)]

private theorem pair_square {L : Type} [Field L] (d : Fin r → Lˣ) :
    (∏ i, ∏ j ∈ Finset.univ.erase i, ((d i : L) + d j)) =
      (∏ p : KPIndexPair r, ((d p.1.1 : L) + d p.1.2)) ^ 2 := by
  let f (p : Fin r × Fin r) := (d p.1 : L) + d p.2
  have hswap : (∏ p : Fin r × Fin r, if p.2 < p.1 then f p else 1) =
      ∏ p : Fin r × Fin r, if p.1 < p.2 then f p else 1 := by
    apply Fintype.prod_equiv (Equiv.prodComm _ _)
    intro p
    simp [f, add_comm]
  rw [sq]
  have hpair := Finset.prod_subtype (F := inferInstance) (p := fun p : Fin r × Fin r => p.1 < p.2)
    (Finset.univ.filter fun p => p.1 < p.2) (by simp) f
  change _ = (∏ p : KPIndexPair r, f p.val) * ∏ p : KPIndexPair r, f p.val
  rw [← hpair, Finset.prod_filter]
  conv_rhs => lhs; rw [← hswap]
  rw [← Finset.prod_mul_distrib, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.filter_ne', Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [f, hij, hij.asymm, hij.ne']
  · simp
  · simp [f, hji, hji.asymm, hji.ne]

variable [CharZero F]

-- Enumerate the embeddings by the diagonal entries, then pair the two orders of each sum.
private theorem norm_second (x : GeneralLinear r F) [Fact (Irreducible x.val.charpoly)]
    (h : GeneralLinear r (AlgebraicClosure F)) (d : Fin r → (AlgebraicClosure F)ˣ)
    (hd : h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F (AlgebraicClosure F)) x * h =
        diagonalUnits d) (hinj : Function.Injective d) :
    Algebra.norm F (second r x.val.charpoly (AdjoinRoot.root x.val.charpoly)) =
      kpRootSumDiscriminant x.val ^ 2 := by
  classical
  let L := AlgebraicClosure F
  let E := AdjoinRoot x.val.charpoly
  let : FiniteDimensional F E := x.val.charpoly_monic.finite_adjoinRoot
  let e (i : Fin r) : E →ₐ[F] L := AdjoinRoot.liftAlgHom x.val.charpoly (Algebra.ofId F L)
    (d i : L) (root_of_diagonal x h d hd i)
  have he (i) : e i (AdjoinRoot.root x.val.charpoly) = (d i : L) :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  have hb : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card, AlgHom.card]
    refine ⟨fun i j hij => hinj (Units.ext ?_), ?_⟩
    · rw [← he i, ← he j, hij]
    · rw [(AdjoinRoot.powerBasis x.val.charpoly_monic.ne_zero).finrank,
        AdjoinRoot.powerBasis_dim, Matrix.charpoly_natDegree_eq_dim]
  apply (algebraMap F L).injective
  rw [Algebra.norm_eq_prod_embeddings, map_pow, map_R x h d hd, ← pair_square]
  symm
  apply Fintype.prod_equiv (Equiv.ofBijective e hb)
  intro i
  change _ = e i (second r x.val.charpoly _)
  rw [map_second, he, second_prod x h d hd]

omit [CharZero F] in
private theorem scalar_diagonal {L : Type} [Field L] [Algebra F L]
    (x : GeneralLinear r F) (h : GeneralLinear r L) (d : Fin r → Lˣ)
    (hd : h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F L) x * h = diagonalUnits d)
    (z : Fˣ) : h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F L) (scalar z * x) * h =
      diagonalUnits (fun i => Units.map (algebraMap F L).toMonoidHom z * d i) := by
  let w := Units.map (algebraMap F L).toMonoidHom z
  rw [map_mul, Matrix.GeneralLinearGroup.map_scalar, ← mul_assoc]
  change h⁻¹ * scalar w * Matrix.GeneralLinearGroup.map (algebraMap F L) x * h = _
  rw [show h⁻¹ * scalar w = scalar w * h⁻¹ from
    (Matrix.GeneralLinearGroup.scalar_commute w h⁻¹).symm, mul_assoc (scalar w),
    mul_assoc (scalar w), hd]
  change scalar w * diagonalUnits d = _
  rw [← diagonalUnits_const_eq_scalar, ← map_mul]
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

-- Specialize norm compatibility to the spectral valuation used in kpStarSignFactor.
private theorem hilbert_norm {E : Type} [Field E] [CharZero E] [Algebra F E]
    [FiniteDimensional F E] (a : Eˣ) (z : Fˣ) :
    letI := FiniteExtension.normedField F E
    letI := FiniteExtension.valuativeRel F E
    letI := FiniteExtension.isLocalField F E
    hilbertSymbol E a (Units.map (algebraMap F E).toMonoidHom z) =
      hilbertSymbol F (normUnits F E a) z := by
  let := FiniteExtension.normedField F E
  let := FiniteExtension.valuativeRel F E
  let := FiniteExtension.isLocalField F E
  let := ClassFieldTheory.Local.Artin.spectral_hasExtension F E
  have hF : (primitiveRoots 2 F).Nonempty :=
    ⟨-1, (mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  have hE : (primitiveRoots 2 E).Nonempty :=
    ⟨-1, (mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  have h := hilbertNormResidueNorm F E 2 hF hE a z
  rw [hilbertNormResidue_quadratic, hilbertNormResidue_quadratic, map_intCast] at h
  exact Units.ext (Int.cast_injective (α := E) h)

set_option maxHeartbeats 600000 in
private theorem sign_eval {E : Type} [Field E] [CharZero E] [Algebra F E]
    [FiniteDimensional F E] (hdim : Module.finrank F E = r)
    (x : GeneralLinear r F) (hp : Irreducible x.val.charpoly) (a b : Eˣ) (R : Fˣ)
    (ha : aeval (a : E) x.val.charpoly = 0)
    (hb : second r x.val.charpoly (a : E) = (b : E))
    (hR : kpRootSumDiscriminant x.val = (R : F)) :
    letI := FiniteExtension.normedField F E
    letI := FiniteExtension.valuativeRel F E
    letI := FiniteExtension.isLocalField F E
    kpStarSign x = hilbertSymbol E a b * hilbertSymbol F (-1) R := by
  classical
  let := FiniteExtension.normedField F E
  let := FiniteExtension.valuativeRel F E
  let := FiniteExtension.isLocalField F E
  let p := x.val.charpoly
  have hR0 : kpRootSumDiscriminant x.val ≠ 0 := hR ▸ R.ne_zero
  have hR' : Units.mk0 _ hR0 = R := Units.ext hR
  change ((UniqueFactorizationMonoid.normalizedFactors p).map (kpStarSignFactor r p)).prod *
    (if hz : kpRootSumDiscriminant x.val ≠ 0 then hilbertSymbol F (-1) (Units.mk0 _ hz)
     else 1) = _
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hp,
    (normalize_eq_self_iff_monic hp.ne_zero).mpr (Matrix.charpoly_monic _),
    Multiset.map_singleton, Multiset.prod_singleton, dite_eq_left hR0, hR', mul_left_inj]
  let L := AdjoinRoot p
  let : Fact (Irreducible p) := ⟨hp⟩
  let : FiniteDimensional F L := (AdjoinRoot.powerBasis hp.ne_zero).finite
  let := FiniteExtension.normedField F L
  let := FiniteExtension.valuativeRel F L
  let := FiniteExtension.isLocalField F L
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let u := AdjoinRoot.root p
  let v := second r p u
  let e : L →ₐ[F] E := AdjoinRoot.liftAlgHom p (Algebra.ofId F E) (a : E) ha
  have he : Function.Surjective e := by
    have heq : Module.finrank F L = Module.finrank F E := by
      rw [(AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hdim]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq
      (f := e.toLinearMap)).mp e.injective
  have hu : e u = (a : E) := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hv : e v = (b : E) := by rw [show v = second r p u from rfl, map_second, hu]; exact hb
  have hu0 : u ≠ 0 := fun h => a.ne_zero (by rw [← hu, h, map_zero])
  have hv0 : v ≠ 0 := fun h => b.ne_zero (by rw [← hv, h, map_zero])
  rw [kpStarSignFactor, dite_eq_left hp]
  change (if h : u ≠ 0 ∧ v ≠ 0 then
    hilbertSymbol L (Units.mk0 u h.1) (Units.mk0 v h.2) else 1) = _
  rw [dite_eq_left ⟨hu0, hv0⟩]
  have hone : hilbertSymbol L (Units.mk0 u hu0) (Units.mk0 v hv0) = 1 ↔
      hilbertSymbol E a b = 1 := by
    rw [hilbertSymbol_eq_one_iff, hilbertSymbol_eq_one_iff]
    simp only [Units.val_mk0]
    constructor
    · rintro ⟨s,t,hst⟩
      exact ⟨e s, e t, by simpa only [map_sub, map_pow, map_mul, hu, hv] using congrArg e hst⟩
    · rintro ⟨s,t,hst⟩
      obtain ⟨s, rfl⟩ := he s
      obtain ⟨t, rfl⟩ := he t
      refine ⟨s,t,(show Function.Injective e from e.injective) ?_⟩
      rwa [map_sub, map_pow, map_mul, map_pow, hu, hv]
  rcases hilbertSymbol_eq_one_or a b with h | h
  · exact (hone.mpr h).trans h.symm
  · exact ((hilbertSymbol_eq_one_or _ _).resolve_left (hone.not.mpr
      (by rw [h]; decide))).trans h.symm

private theorem hilbert_change {E : Type} [Field E] [CharZero E] [Algebra F E]
    [FiniteDimensional F E] (hdim : Module.finrank F E = r)
    (a b : Eˣ) (z R : Fˣ) (hb : normUnits F E b = R ^ 2) :
    letI := FiniteExtension.normedField F E
    letI := FiniteExtension.valuativeRel F E
    letI := FiniteExtension.isLocalField F E
    let w := Units.map (algebraMap F E).toMonoidHom z
    hilbertSymbol E (w * a) (w ^ (r - 1) * b) =
      hilbertSymbol F z (normUnits F E a) ^ (r - 1) * hilbertSymbol E a b := by
  let := FiniteExtension.normedField F E
  let := FiniteExtension.valuativeRel F E
  let := FiniteExtension.isLocalField F E
  let w := Units.map (algebraMap F E).toMonoidHom z
  have hw : normUnits F E w = z ^ r := by
    apply Units.ext
    change Algebra.norm F (algebraMap F E (z : F)) = (z : F) ^ r
    rw [Algebra.norm_algebraMap, hdim]
  have hs : hilbertSymbol E w w ^ (r - 1) = 1 := by
    rw [hilbert_norm w z, hw, hilbertSymbol_comm, map_pow, ← pow_mul]
    have he : Even (r * (r - 1)) := by
      rcases Nat.even_or_odd r with he | ⟨k,hk⟩
      · exact he.mul_right _
      · exact (show Even (r - 1) from ⟨k,by omega⟩).mul_left _
    obtain ⟨k,hk⟩ := he
    rw [hk, ← two_mul, pow_mul, Int.units_sq, one_pow]
  change hilbertSymbol E (w * a) (w ^ (r - 1) * b) = _
  rw [hilbertSymbol_mul_left, map_mul, map_pow, hs, one_mul, hilbertSymbol_comm w b,
    hilbert_norm b z, hb, hilbertSymbol_sq_left, one_mul, map_mul, map_pow,
    hilbert_norm a z, hilbertSymbol_comm]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem irreducible_diag {L : Type} [Field L] [Algebra F L]
    (x : GeneralLinear r F) (hx : JacquetLanglands.IsRegularElliptic (x ^ n))
    (h : GeneralLinear r L) (d : Fin r → Lˣ)
    (hd : h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F L) x * h = diagonalUnits d)
    (i : Fin r) : Irreducible x.val.charpoly := by
  apply irreducible_of_power_root x hx _ (root_of_diagonal x h d hd i)
  have hd' : h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F L) (x ^ n) * h =
      diagonalUnits (d ^ n) := by
    rw [map_pow, map_pow, ← hd]
    simpa only [inv_inv] using (conj_pow (a := h⁻¹)
      (b := Matrix.GeneralLinearGroup.map (algebraMap F L) x) (i := n)).symm
  exact root_of_diagonal _ h _ hd' i

set_option maxHeartbeats 1000000 in
private theorem sign_change (hr : 0 < r) (he : Even n) (x : GeneralLinear r F)
    (hx : JacquetLanglands.IsRegularElliptic (x ^ n)) (z : Fˣ) (hz : z ^ n = 1) :
    kpStarSign (scalar z * x) =
      (hilbertSymbol F z (determinant x) ^ (r - 1) *
        hilbertSymbol F z z ^ Fintype.card (KPIndexPair r)) * kpStarSign x := by
  classical
  let L := AlgebraicClosure F
  let i : Fin r := ⟨0, hr⟩
  obtain ⟨h,d,hd,hinj⟩ := diagonalize x hx
  let x' := scalar z * x
  let t := Units.map (algebraMap F L).toMonoidHom z
  let d' := fun j => t * d j
  have hd' : h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F L) x' * h = diagonalUnits d' :=
    scalar_diagonal x h d hd z
  have hx' : JacquetLanglands.IsRegularElliptic (x' ^ n) := by
    have hc : Commute (scalar z) x := Matrix.GeneralLinearGroup.scalar_commute z x
    rw [show x' = scalar z * x from rfl, hc.mul_pow, ← map_pow, hz, map_one, one_mul]
    exact hx
  have hp := irreducible_diag x hx h d hd i
  have hp' := irreducible_diag x' hx' h d' hd' i
  have hR : kpRootSumDiscriminant x.val ≠ 0 := by
    apply (map_ne_zero (algebraMap F L)).mp
    rw [map_R x h d hd]
    apply Finset.prod_ne_zero_iff.mpr
    intro p _ hzero
    apply p.property.ne (hinj ?_)
    apply Units.ext
    change (d p.val.1 : L) ^ n = (d p.val.2 : L) ^ n
    rw [eq_neg_of_add_eq_zero_left hzero, he.neg_pow]
  let R := Units.mk0 _ hR
  let m := Fintype.card (KPIndexPair r)
  have hR' : kpRootSumDiscriminant x'.val = (↑(z ^ m * R) : F) := by
    apply (algebraMap F L).injective
    change algebraMap F L _ = algebraMap F L ((z : F) ^ m * kpRootSumDiscriminant x.val)
    rw [map_mul, map_pow, map_R x h d hd, map_R x' h d' hd']
    simp only [d', t, Units.val_mul, Units.coe_map, ← mul_add,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, m]
    rfl
  let : Fact (Irreducible x.val.charpoly) := ⟨hp⟩
  let E := AdjoinRoot x.val.charpoly
  let : FiniteDimensional F E := x.val.charpoly_monic.finite_adjoinRoot
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have hdim : Module.finrank F E = r := by
    rw [(AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let u := AdjoinRoot.root x.val.charpoly
  let v := second r x.val.charpoly u
  have hu : Algebra.norm F u = (determinant x : F) := by
    change Algebra.norm F (AdjoinRoot.root x.val.charpoly) = x.val.det
    rw [← AdjoinRoot.powerBasis_gen hp.ne_zero, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
      AdjoinRoot.minpoly_powerBasis_gen_of_monic x.val.charpoly_monic,
      Matrix.det_eq_sign_charpoly_coeff]
    simp
  have hv : Algebra.norm F v = kpRootSumDiscriminant x.val ^ 2 :=
    norm_second x h d hd (fun j k hjk => hinj (congrArg (fun s => s ^ n) hjk))
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at hu
    exact (determinant x).ne_zero hu.symm
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at hv
    exact pow_ne_zero 2 hR hv.symm
  let a : Eˣ := Units.mk0 _ hu0
  let b : Eˣ := Units.mk0 _ hv0
  let w := Units.map (algebraMap F E).toMonoidHom z
  have ha : normUnits F E a = determinant x := Units.ext hu
  have hb : normUnits F E b = R ^ 2 := Units.ext hv
  let e : E →ₐ[F] L := AdjoinRoot.liftAlgHom x.val.charpoly (Algebra.ofId F L)
    (d i : L) (root_of_diagonal x h d hd i)
  have ei : Function.Injective e := e.injective
  have ea : e (a : E) = (d i : L) := AdjoinRoot.liftAlgHom_root _ _ _ _
  have ew : e (w : E) = (t : L) := e.commutes (z : F)
  have ea' : e (↑(w * a) : E) = (d' i : L) := by rw [Units.val_mul, map_mul, ew, ea]; rfl
  have ha0 : aeval (a : E) x.val.charpoly = 0 := by
    apply ei
    rw [← aeval_algHom_apply, ea, map_zero, root_of_diagonal x h d hd i]
  have ha' : aeval (↑(w * a) : E) x'.val.charpoly = 0 := by
    apply ei
    rw [← aeval_algHom_apply, ea', map_zero, root_of_diagonal x' h d' hd' i]
  have hb' : second r x'.val.charpoly (↑(w * a) : E) = (↑(w ^ (r-1) * b) : E) := by
    apply ei
    have eb : e (b : E) = second r x.val.charpoly (d i : L) :=
      (map_second e x.val.charpoly (a : E)).trans (by rw [ea])
    rw [map_second, ea', Units.val_mul (w ^ (r-1)) b, Units.val_pow_eq_pow_val, map_mul, map_pow, ew, eb,
      second_prod x h d hd, second_prod x' h d' hd']
    simp only [d', Units.val_mul, ← mul_add, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hs := sign_eval hdim x hp a b R ha0 rfl rfl
  have hs' := sign_eval hdim x' hp' (w * a) (w ^ (r-1) * b) (z ^ m * R) ha' hb' hR'
  let := FiniteExtension.normedField F E
  let := FiniteExtension.valuativeRel F E
  let := FiniteExtension.isLocalField F E
  change kpStarSign x' = _
  rw [hs', hs, hilbert_change hdim a b z R hb, ha, map_mul, map_pow,
    hilbertSymbol_self z, hilbertSymbol_comm z (-1)]
  dsimp only [m]
  exact mul_mul_mul_comm _ _ _ _

variable [NeZero n]

private theorem choose_pairing (he : Even n) (hζ : (primitiveRoots n F).Nonempty)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (a b : Fˣ) : H a b ^ n.choose 2 = kpSignRootOfUnity he (hilbertSymbol F a b) := by
  have hchoose : n.choose 2 = n / 2 * (n - 1) := by
    obtain ⟨m, hm⟩ := he
    rw [show n = 2 * m by omega, Nat.choose_two_right,
      show 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) by ring]
    simp only [Nat.mul_div_cancel_left _ two_pos]
  have hpred : n - 1 = 2 * (n / 2 - 1) + 1 := by
    obtain ⟨m, hm⟩ := he
    have := NeZero.ne n
    omega
  rw [hchoose, pow_mul, kpHilbertPairing_pow_half he hζ H hH]
  change kpSignRootOfUnity he _ ^ (n - 1) = _
  rw [hpred, pow_succ, pow_mul, ← map_pow, Int.units_sq, map_one, one_pow, one_mul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] [NeZero n] in
private theorem correction_mul (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (x y : GeneralLinear r F) :
    kpDeterminantStarCorrection H c (x * y) =
      kpDeterminantStarCorrection H c x * kpDeterminantStarCorrection H c y := by
  unfold kpDeterminantStarCorrection
  rw [map_mul, map_mul H, MonoidHom.mul_apply, map_mul, map_mul, hskew (determinant x) (determinant y),
    mul_assoc, ← mul_assoc (H (determinant x) (determinant y)), mul_inv_cancel,
    one_mul, mul_zpow]

private theorem scalar_section (he : Even n) (hζ : (primitiveRoots n F).Nonempty)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (hσ : ∀ s t : Fin r → Fˣ, σ (diagonalUnits s, diagonalUnits t) = torusPairing H c s t)
    (z : Fˣ) (hz : z ^ n = 1) :
    sectionMap σ (scalar z) ^ n = inl σ
      (kpSignRootOfUnity he (hilbertSymbol F z z ^ Fintype.card (KPIndexPair r)) *
        (kpDeterminantStarCorrection H c (scalar (n := r) z))⁻¹) := by
  let t : Fin r → Fˣ := fun _ => z
  have ht : t ^ n = 1 := funext fun _ => hz
  have hp : (∏ ij : Fin r × Fin r with ij.1 < ij.2, H (t ij.1) (t ij.2)) =
      ∏ _ : KPIndexPair r, H z z := Finset.prod_subtype _ (by simp) _
  rw [← diagonalUnits_const_eq_scalar (r := r) z, sectionMap_diagonalUnits_pow σ H c hσ,
    ht, map_one, show sectionMap σ 1 = 1 from rfl, mul_one, torusPairing_apply, hp,
    Finset.prod_const, Finset.card_univ, mul_pow, pow_right_comm, choose_pairing he hζ H hH,
    map_pow, kpDeterminantStarCorrection, determinant_diagonalUnits, diagonalDeterminant_apply,
    ← Nat.choose_two_right, zpow_neg, inv_inv, zpow_mul, zpow_natCast]

private theorem commutator_power (hr : 0 < r) (he : Even n) (hζ : (primitiveRoots n F).Nonempty)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (z d : Fˣ) :
    (H z d ^ ((r : ℤ) * (2 * c + 1) - 1)) ^ n.choose 2 =
      kpSignRootOfUnity he (hilbertSymbol F z d ^ (r - 1)) := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    choose_pairing he hζ H hH, ← map_zpow,
    show (r : ℤ) * (2 * c + 1) - 1 = 2 * ((r : ℤ) * c) + ((r - 1 : ℕ) : ℤ) by
      rw [Nat.cast_sub hr]; push_cast; ring,
    zpow_add, zpow_mul, zpow_ofNat, Int.units_sq, one_zpow, one_mul, zpow_natCast]

private theorem even_lift (hr : 0 < r) (he : Even n) (hn : (n : F) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hσ : ∀ s t : Fin r → Fˣ, (K.pointwiseMul (determinantTwist H c))
      (diagonalUnits s, diagonalUnits t) = torusPairing H c s t)
    (x : GeneralLinear r F) (hx : JacquetLanglands.IsRegularElliptic (x ^ n))
    (z : Fˣ) (hz : z ^ n = 1) :
    kpTwistedStarMap hn K H c (scalar z * x) = kpTwistedStarMap hn K H c x := by
  let σ := K.pointwiseMul (determinantTwist H c)
  let X := sectionMap σ (scalar z)
  let Y := sectionMap σ x
  -- The commutator contributes α and the scalar diagonal contributes β and δ⁻¹.
  let α := kpSignRootOfUnity (F := F) he (hilbertSymbol F z (determinant x) ^ (r - 1))
  let β := kpSignRootOfUnity (F := F) he (hilbertSymbol F z z ^ Fintype.card (KPIndexPair r))
  let δ := kpDeterminantStarCorrection H c (scalar (n := r) z)
  let η := kpDeterminantStarCorrection H c x
  let s := kpSignRootOfUnity (F := F) he (kpStarSign x)
  have hβ : β * β = 1 := by
    dsimp only [β]
    rw [← map_mul, ← sq, Int.units_sq, map_one]
  have hcomm : ⁅X,Y⁆ ^ n.choose 2 = inl σ α := by
    rw [commutator_scalar_lift H c σ hσ hskew n hn hA z X Y rfl, ← map_pow,
      commutator_power hr he hζ H c hH]
    rfl
  have hcentral : ⁅X,Y⁆ ∈ Subgroup.center σ.Extension := by
    rw [commutator_scalar_lift H c σ hσ hskew n hn hA z X Y rfl]
    exact σ.inl_mem_center _
  have hpow : inl σ α * kpNthPowerLift σ n (scalar z * x) =
      inl σ (β * δ⁻¹) * kpNthPowerLift σ n x := by
    have h := mul_pow_mul_commutatorElement_pow_choose hcentral n
    have hX : X ^ n = inl σ (β * δ⁻¹) := scalar_section he hζ H c hH σ hσ z hz
    have hproj : projection σ (X * Y) = scalar z * x := by
      simp only [X, Y, map_mul, NormalizedTwoCocycle.Extension.projection_sectionMap]
    rw [← Subgroup.mem_center_iff.mp (σ.inl_mem_center α), ← hproj,
      ← pow_eq_kpNthPowerLift σ hA, ← hcomm, h, hX]
    rfl
  have hs : kpSignRootOfUnity (F := F) he (kpStarSign (scalar z * x)) = (α * β) * s := by
    rw [sign_change hr he x hx z hz, map_mul, map_mul]
  have hc : δ * η * (α * β * s) = (η * s * (δ * β)) * α := by ac_rfl
  have hcancel : (η * s * (δ * β)) * (β * δ⁻¹) = η * s := by
    rw [mul_assoc, ← mul_assoc (δ * β), mul_assoc δ, hβ, mul_one, mul_inv_cancel, mul_one]
  unfold kpTwistedStarMap kpStarMap
  rw [dite_eq_left he, dite_eq_left he, hs, correction_mul H c hskew]
  conv_lhs => rw [← mul_assoc, ← map_mul (inl σ)]
  conv_rhs => rw [← mul_assoc, ← map_mul (inl σ)]
  change inl σ (δ * η * (α * β * s)) * kpNthPowerLift σ n (scalar z * x) =
    inl σ (η * s) * kpNthPowerLift σ n x
  rw [hc, map_mul, mul_assoc, hpow, ← mul_assoc, ← map_mul, hcancel]

end EllipticStar

/-- The corrected star lift is unchanged under scalar `n`-th roots of unity
when the `n`-th power is regular elliptic. -/
theorem kpEllipticStarScalar : KPEllipticStarScalarStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ K x hx z
  have hz : z.val ^ n = 1 := (mem_rootsOfUnity _ _).mp z.property
  have hskew (a b : Fˣ) : H b a = (H a b)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rcases hH with rfl | rfl
    · exact hilbertNormResidue_mul_swap hζ a b
    · simp only [MonoidHom.inv_apply, hilbertNormResiduePairing_apply, ← mul_inv,
        hilbertNormResidue_mul_swap hζ, inv_one]
  have hinv (a b : Fˣ) : H⁻¹ a b * H⁻¹ b a = 1 := by
    simp only [MonoidHom.inv_apply, hskew a b, inv_inv, inv_mul_cancel]
  have hK (s t : Fin r → Fˣ) : K (diagonalUnits s, diagonalUnits t) = torusPairing H 0 s t :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun i => hψ _) hinv s t
  have hσ (s t : Fin r → Fˣ) : (K.pointwiseMul (determinantTwist H c))
      (diagonalUnits s, diagonalUnits t) = torusPairing H c s t := by
    rw [CentralTwoCocycle.pointwiseMul_apply, hK, determinantTwist_apply,
      determinant_diagonalUnits, determinant_diagonalUnits,
      torusPairing_apply, zpow_zero, mul_one, torusPairing_apply]
    rfl
  rcases Nat.even_or_odd n with he | ho
  · exact EllipticStar.even_lift hr he hn hζ hA K H c hH hskew hσ x hx z.val hz
  · rw [kpTwistedStarMap_scalar_mul_of_odd hn ho K H c hA hσ, scalarPowerLift, hz, map_one]
    exact one_mul _

end Langlands.KazhdanPatterson
