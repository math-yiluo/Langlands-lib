import Langlands.Covering.KazhdanPatterson.KPEllipticStarNorm
import Langlands.BaseChange.AuxiliaryRegularElliptic

/-! # Scalar covariance of the elliptic star sign -/

noncomputable section

namespace Langlands.KazhdanPatterson.EllipticStar

open _root_.Polynomial JacquetLanglands GeneralLinear LocalClassField LocalField

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r : ℕ}

private theorem symbol_map {L E : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [NeZero (2 : L)] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [NeZero (2 : E)]
    (e : L →+* E) (he : Function.Surjective e) (x y : Lˣ) (a b : Eˣ)
    (hx : e x = a) (hy : e y = b) : hilbertSymbol L x y = hilbertSymbol E a b := by
  have h : hilbertSymbol L x y = 1 ↔ hilbertSymbol E a b = 1 := by
    rw [hilbertSymbol_eq_one_iff, hilbertSymbol_eq_one_iff]
    constructor
    · rintro ⟨u,v,huv⟩
      exact ⟨e u, e v, by simpa only [map_sub, map_pow, map_mul, hx, hy] using congrArg e huv⟩
    · rintro ⟨u,v,huv⟩
      obtain ⟨s,rfl⟩ := he u
      obtain ⟨t,rfl⟩ := he v
      exact ⟨s,t,e.injective (by simpa only [map_sub, map_pow, map_mul, hx, hy] using huv)⟩
  rcases Int.units_eq_one_or (hilbertSymbol L x y) with h1 | h1
  · exact h1.trans (h.mp h1).symm
  rcases Int.units_eq_one_or (hilbertSymbol E a b) with h2 | h2
  · exact False.elim ((by decide : (-1 : ℤˣ) ≠ 1) (h1.symm.trans (h.mpr h2)))
  exact h1.trans h2.symm

private theorem sign_eval (g : GeneralLinear r F) (hg : Irreducible g.val.charpoly)
    (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]
    (hd : Module.finrank F L = r) (x y : Lˣ) (R : Fˣ)
    (hx : aeval (x : L) g.val.charpoly = 0)
    (hy : (-1) ^ r * aeval (-(x : L)) g.val.charpoly / (2 * (x : L)) = (y : L))
    (hR : kpRootSumDiscriminant g.val = (R : F)) :
    kpStarSign g = hilbertSymbol L x y * hilbertSymbol F (-1) R := by
  classical
  let P := g.val.charpoly
  let _ : Fact (Irreducible P) := ⟨hg⟩
  let _ : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  let := FiniteExtension.normedField F (AdjoinRoot P)
  let := FiniteExtension.valuativeRel F (AdjoinRoot P)
  have := FiniteExtension.isLocalField F (AdjoinRoot P)
  have := charZero_of_injective_algebraMap (algebraMap F (AdjoinRoot P)).injective
  let e := AdjoinRoot.liftAlgHom P (Algebra.ofId F L) (x : L) hx
  have hdim : Module.finrank F (AdjoinRoot P) = Module.finrank F L := by
    rw [(AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hd,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have he : Function.Surjective e :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := e.toLinearMap)).mp e.injective
  let u := AdjoinRoot.root P
  let v := (-1) ^ r * aeval (-u) P / (2 * u)
  have hu : e u = (x : L) := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hv : e v = (y : L) := by
    dsimp only [v]
    rw [map_div₀, map_mul, map_pow, map_neg, map_one, ← aeval_algHom_apply, map_neg,
      map_mul, map_ofNat, hu, hy]
  have hu0 : u ≠ 0 := fun h => x.ne_zero (by rw [← hu, h, map_zero])
  have hv0 : v ≠ 0 := fun h => y.ne_zero (by rw [← hv, h, map_zero])
  unfold kpStarSign
  dsimp only
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hg,
    (normalize_eq_self_iff_monic hg.ne_zero).mpr (Matrix.charpoly_monic _),
    Multiset.map_singleton, Multiset.prod_singleton, hR, dite_eq_left R.ne_zero,
    Units.mk0_val, kpStarSignFactor, dite_eq_left hg]
  congr 1
  change (if h : u ≠ 0 ∧ v ≠ 0 then
    hilbertSymbol (AdjoinRoot P) (Units.mk0 u h.1) (Units.mk0 v h.2) else 1) = _
  rw [dite_eq_left ⟨hu0,hv0⟩]
  exact symbol_map e.toRingHom he _ _ _ _ hu hv

private theorem symbol_scale (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L]
    (hd : Module.finrank F L = r) (x y : Lˣ) (a R : Fˣ) (hy : normUnits F L y = R ^ 2) :
    letI := FiniteExtension.normedField F L
    letI := FiniteExtension.valuativeRel F L
    haveI := FiniteExtension.isLocalField F L
    haveI := charZero_of_injective_algebraMap (algebraMap F L).injective
    let A := Units.map (algebraMap F L).toMonoidHom a
    hilbertSymbol L (A * x) (A ^ (r - 1) * y) =
      hilbertSymbol L x y * hilbertSymbol F a (normUnits F L x) ^ (r - 1) := by
  let := FiniteExtension.normedField F L
  let := FiniteExtension.valuativeRel F L
  have := FiniteExtension.isLocalField F L
  have := charZero_of_injective_algebraMap (algebraMap F L).injective
  intro A
  have hn : normUnits F L A = a ^ r := by
    apply Units.ext
    change Algebra.norm F (algebraMap F L (a : F)) = _
    rw [Algebra.norm_algebraMap, hd, Units.val_pow_eq_pow_val]
  have haa : hilbertSymbol L A A ^ (r - 1) = 1 := by
    rw [hilbert_norm L A a, hn, hilbertSymbol_comm, map_pow, ← pow_mul]
    obtain ⟨m, hm⟩ := (Nat.even_mul_pred_self r).two_dvd
    rw [hm, pow_mul, Int.units_sq, one_pow]
  rw [map_mul, map_pow, hilbertSymbol_mul_left, mul_pow, haa, one_mul,
    hilbertSymbol_mul_left, hilbertSymbol_comm A y, hilbert_norm L y a, hy,
    hilbertSymbol_sq_left, one_mul, hilbert_norm L x a, hilbertSymbol_comm _ a, mul_comm]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem rootSum_scale (a : F) (M : Matrix (Fin r) (Fin r) F) :
    kpRootSumDiscriminant (a • M) = a ^ Fintype.card (KPIndexPair r) * kpRootSumDiscriminant M := by
  have h : kpSkewDerivationMatrix (a • M) = a • kpSkewDerivationMatrix M := by
    ext p q
    simp only [kpSkewDerivationMatrix, Matrix.smul_apply, smul_eq_mul, mul_add, mul_sub,
      mul_ite, mul_zero]
  rw [kpRootSumDiscriminant, h, Matrix.det_smul, kpRootSumDiscriminant]

/-- Scaling an elliptic matrix changes the sign by two quadratic symbols over the base. -/
theorem sign_scalar (hr : 0 < r) (g : GeneralLinear r F) (hg : IsRegularElliptic g)
    (hR : kpRootSumDiscriminant g.val ≠ 0) (a : Fˣ) :
    kpStarSign (scalar a * g) = kpStarSign g *
      (hilbertSymbol F a (determinant g) ^ (r - 1) *
       hilbertSymbol F a a ^ Fintype.card (KPIndexPair r)) := by
  let P := g.val.charpoly
  let L := AdjoinRoot P
  let _ : Fact (Irreducible P) := ⟨hg.2⟩
  let _ : FiniteDimensional F L := (AdjoinRoot.powerBasis hg.2.ne_zero).finite
  let := FiniteExtension.normedField F L
  let := FiniteExtension.valuativeRel F L
  have := FiniteExtension.isLocalField F L
  have := charZero_of_injective_algebraMap (algebraMap F L).injective
  have hd : Module.finrank F L = r := by
    rw [(AdjoinRoot.powerBasis hg.2.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨hx,hy⟩ := root_norms g hg
  let R := Units.mk0 _ hR
  let u := AdjoinRoot.root P
  let v := (-1) ^ r * aeval (-u) P / (2 * u)
  have hu : u ≠ 0 := fun h => g.det_ne_zero (by rw [← hx, show AdjoinRoot.root P = 0 from h,
    Algebra.norm_zero])
  have hv : v ≠ 0 := by
    intro h
    apply pow_ne_zero 2 hR
    change Algebra.norm F v = _ at hy
    rw [← hy,h,Algebra.norm_zero]
  let x : Lˣ := Units.mk0 u hu
  let y : Lˣ := Units.mk0 v hv
  let A := Units.map (algebraMap F L).toMonoidHom a
  have hroot : aeval (x : L) P = 0 := AdjoinRoot.eval₂_root P
  have hm : (scalar a * g).val = (a : F) • g.val := by
    change Matrix.scalar _ (a : F) * _ = _
    rw [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
  have hga : Irreducible (scalar a * g).val.charpoly := by
    rw [hm]
    exact BaseChange.ResidueRigidity.irreducible_charpoly_smul a.ne_zero hg.2
  have he (z : L) : aeval ((A : L) * z) (scalar a * g).val.charpoly =
      (A : L) ^ r * aeval z P := by
    rw [hm, BaseChange.ResidueRigidity.charpoly_smul a.ne_zero, Fintype.card_fin,
      map_mul, aeval_C, map_pow, aeval_comp, map_mul, aeval_C, map_inv₀, aeval_X]
    change (A : L) ^ r * aeval ((A : L)⁻¹ * (A * z)) P = _
    rw [inv_mul_cancel_left₀ A.ne_zero]
  have hx' : aeval (↑(A * x) : L) (scalar a * g).val.charpoly = 0 := by
    rw [Units.val_mul, he, hroot, mul_zero]
  have hy' : (-1) ^ r * aeval (-(↑(A * x) : L)) (scalar a * g).val.charpoly /
      (2 * (↑(A * x) : L)) = (↑(A ^ (r-1) * y) : L) := by
    rw [Units.val_mul, ← mul_neg, he, Units.val_mul, Units.val_pow_eq_pow_val]
    change _ = (A : L) ^ (r-1) * ((-1) ^ r * aeval (-(x : L)) P / (2 * (x : L)))
    rw [show (A : L) ^ r = (A : L) ^ (r-1) * A by rw [← pow_succ, Nat.sub_add_cancel hr]]
    field_simp [A.ne_zero]
  have hR' : kpRootSumDiscriminant (scalar a * g).val =
      (↑(a ^ Fintype.card (KPIndexPair r) * R) : F) := by
    rw [hm, rootSum_scale, Units.val_mul, Units.val_pow_eq_pow_val]
    rfl
  have hxN : normUnits F L x = determinant g := Units.ext hx
  rw [sign_eval g hg.2 L hd x y R hroot rfl rfl,
    sign_eval _ hga L hd _ _ _ hx' hy' hR', symbol_scale L hd x y a R (Units.ext hy),
    hxN, map_mul, map_pow, hilbertSymbol_comm (-1) a, ← hilbertSymbol_self]
  ac_rfl

end Langlands.KazhdanPatterson.EllipticStar
