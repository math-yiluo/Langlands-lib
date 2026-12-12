import Langlands.Covering.KazhdanPatterson.MetaplecticStarMap
import Langlands.ClassFieldTheory.Local.Artin.FiniteArtinNormalization
import Langlands.KTheory.HilbertNormResidueNormProof
import Langlands.KTheory.HilbertNormResidueQuadraticProof
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! # The change of a star-sign factor when its roots are scaled -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.Polynomial UniqueFactorizationMonoid KTheory LocalClassField
open ClassFieldTheory.Local.Artin LocalField

section Polynomial

variable {F : Type*} [Field F]

/-- Scaling the roots of a polynomial by a unit identifies the two root algebras.
The new root maps to the scalar multiple of the old root. -/
def scaleRootsAdjoinRootEquiv (P : F[X]) (a : Fˣ) :
    AdjoinRoot (P.scaleRoots (a : F)) ≃ₐ[F] AdjoinRoot P := by
  let Q := P.scaleRoots (a : F)
  let x := algebraMap F (AdjoinRoot P) (a : F) * AdjoinRoot.root P
  let y := algebraMap F (AdjoinRoot Q) (↑a⁻¹ : F) * AdjoinRoot.root Q
  have hP : Q.eval₂ (Algebra.ofId F (AdjoinRoot P)) x = 0 := by
    change aeval x Q = 0
    exact scaleRoots_aeval_eq_zero (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  have hQ : P.eval₂ (Algebra.ofId F (AdjoinRoot Q)) y = 0 := by
    change aeval y P = 0
    have h := scaleRoots_aeval_eq_zero (r := (↑a⁻¹ : F))
      (show aeval (AdjoinRoot.root Q) Q = 0 by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    simpa only [Q, ← scaleRoots_mul, Units.mul_inv, scaleRoots_one] using h
  let f := AdjoinRoot.liftAlgHom Q (Algebra.ofId F (AdjoinRoot P)) x hP
  let g := AdjoinRoot.liftAlgHom P (Algebra.ofId F (AdjoinRoot Q)) y hQ
  have hf : f (AdjoinRoot.root Q) = x := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hg : g (AdjoinRoot.root P) = y := AdjoinRoot.liftAlgHom_root _ _ _ _
  refine AlgEquiv.ofAlgHom f g (AdjoinRoot.algHom_ext ?_) (AdjoinRoot.algHom_ext ?_)
  · change f (g (AdjoinRoot.root P)) = AdjoinRoot.root P
    rw [hg]
    dsimp only [y]
    rw [map_mul, AlgHom.commutes, hf]
    dsimp only [x]
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · change g (f (AdjoinRoot.root Q)) = AdjoinRoot.root Q
    rw [hf]
    dsimp only [x]
    rw [map_mul, AlgHom.commutes, hg]
    dsimp only [y]
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

@[simp]
theorem scaleRootsAdjoinRootEquiv_root (P : F[X]) (a : Fˣ) :
    scaleRootsAdjoinRootEquiv P a (AdjoinRoot.root (P.scaleRoots (a : F))) =
      algebraMap F (AdjoinRoot P) (a : F) * AdjoinRoot.root P := by
  unfold scaleRootsAdjoinRootEquiv
  rw [AlgEquiv.ofAlgHom_apply, AdjoinRoot.liftAlgHom_root]

private theorem irreducible_scaleRoots {P : F[X]} (hP : Irreducible P) (hm : P.Monic) (a : Fˣ) :
    Irreducible (P.scaleRoots (a : F)) := by
  let : Fact (Irreducible P) := ⟨hP⟩
  have hp : minpoly F (AdjoinRoot.root P) = P := by
    rw [AdjoinRoot.minpoly_root hP.ne_zero, hm.leadingCoeff, inv_one, C_1, mul_one]
  rw [← hp, ← IsIntegrallyClosed.minpoly_smul a.ne_zero (AdjoinRoot.isIntegral_root hP.ne_zero)]
  exact minpoly.irreducible ((AdjoinRoot.isIntegral_root hP.ne_zero).smul (a : F))

open Classical in
/-- The monic irreducible factors of the scaled polynomial are obtained by scaling
the roots of the original monic irreducible factors, with multiplicity. -/
theorem normalizedFactors_scaleRoots {P : F[X]} (hP : P.Monic) (a : Fˣ) :
    normalizedFactors (P.scaleRoots (a : F)) =
      (normalizedFactors P).map (fun Q => Q.scaleRoots (a : F)) := by
  classical
  let s := normalizedFactors P
  have hprod (t : Multiset F[X]) :
      t.prod.scaleRoots (a : F) = (t.map fun Q => Q.scaleRoots (a : F)).prod := by
    induction t using Multiset.induction with
    | empty => simp
    | cons Q t ih =>
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        mul_scaleRoots_of_noZeroDivisors, ih]
  have hp : s.prod = P :=
    (prod_normalizedFactors_eq hP.ne_zero).trans hP.normalize_eq_self
  have hMonic (Q : F[X]) (hQ : Q ∈ s) :
      (Q.scaleRoots (a : F)).Monic :=
    (monic_scaleRoots_iff _).mpr ((Polynomial.mem_normalizedFactors_iff hP.ne_zero).mp hQ).2.1
  change normalizedFactors (P.scaleRoots (a : F)) = s.map _
  rw [← hp, hprod, normalizedFactors_prod_eq]
  · rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    exact fun Q hQ => (hMonic Q hQ).normalize_eq_self
  · intro Q hQ
    obtain ⟨R, hR, rfl⟩ := Multiset.mem_map.mp hQ
    obtain ⟨hirr, hm, _⟩ := (Polynomial.mem_normalizedFactors_iff hP.ne_zero).mp hR
    exact irreducible_scaleRoots hirr hm a

end Polynomial

section QuadraticSymbol

variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [NeZero (2 : F)]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [NeZero (2 : E)]

private theorem signs_eq_of_eq_one_iff {x y : ℤˣ} (h : x = 1 ↔ y = 1) : x = y := by
  rcases Int.units_eq_one_or x with hx | hx
  · exact hx.trans (h.mp hx).symm
  · rcases Int.units_eq_one_or y with hy | hy
    · exact False.elim ((by decide : (-1 : ℤˣ) ≠ 1) (hx.symm.trans (h.mpr hy)))
    · exact hx.trans hy.symm

private theorem hilbertSymbol_ringEquiv (e : E ≃+* F) (u v : Eˣ) :
    hilbertSymbol F (Units.map e.toMonoidHom u) (Units.map e.toMonoidHom v) =
      hilbertSymbol E u v := by
  apply signs_eq_of_eq_one_iff
  rw [hilbertSymbol_eq_one_iff, hilbertSymbol_eq_one_iff]
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨e.symm x, e.symm y, e.injective ?_⟩
    change x ^ 2 - e (u : E) * y ^ 2 = e (v : E) at h
    simpa only [map_sub, map_pow, map_mul, RingEquiv.apply_symm_apply] using h
  · rintro ⟨x, y, h⟩
    refine ⟨e x, e y, ?_⟩
    change e x ^ 2 - e (u : E) * e y ^ 2 = e (v : E)
    simpa only [map_sub, map_pow, map_mul] using congrArg e h

private theorem hasPrimitiveRoot_two (L : Type) [Field L] [NeZero (2 : L)] :
    (primitiveRoots 2 L).Nonempty := by
  refine ⟨-1, (mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one (ringChar L) ?_)⟩
  intro h
  exact two_ne_zero ((CharP.cast_eq_zero_iff L (ringChar L) 2).2 (by rw [h]))

private theorem hilbertSymbol_algebraMap_right [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E]
    [Valuation.HasExtension (ValuativeRel.valuation F) (ValuativeRel.valuation E)]
    (u : Eˣ) (v : Fˣ) :
    hilbertSymbol E u (Units.map (algebraMap F E).toMonoidHom v) =
      hilbertSymbol F (normUnits F E u) v := by
  have h := hilbertNormResidueNorm F E 2 (hasPrimitiveRoot_two F) (hasPrimitiveRoot_two E) u v
  rw [hilbertNormResidue_quadratic, hilbertNormResidue_quadratic, map_intCast] at h
  let x := hilbertSymbol E u (Units.map (algebraMap F E).toMonoidHom v)
  let y := hilbertSymbol F (normUnits F E u) v
  change ((x : ℤ) : E) = ((y : ℤ) : E) at h
  change x = y
  rcases Int.units_eq_one_or x with hx | hx <;>
    rcases Int.units_eq_one_or y with hy | hy <;>
    rw [hx, hy] at h ⊢ <;> norm_num at h
  all_goals
    exfalso
    apply two_ne_zero (α := E)
    first | linear_combination h | linear_combination -h

end QuadraticSymbol

section Factor

variable {F E : Type} [Field F] [Field E] [Algebra F E]

/-- The second entry of the star-sign symbol at a root `x` of the characteristic polynomial
`χ`. It is the product of the sums of `x` and each other root in a splitting field. -/
def kpStarSecondEntry (r : ℕ) (χ : F[X]) (x : E) : E :=
  (-1) ^ r * aeval (-x) χ / (2 * x)

private theorem kpStarSecondEntry_scaleRoots (r : ℕ) (χ : F[X]) (x : E) (a : Fˣ)
    (hχ : χ.natDegree = r) (hr : 0 < r) :
    kpStarSecondEntry r (χ.scaleRoots (a : F)) (algebraMap F E (a : F) * x) =
      algebraMap F E (a : F) ^ (r - 1) * kpStarSecondEntry r χ x := by
  let α := algebraMap F E (a : F)
  have hα : α ≠ 0 := (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr a.ne_zero
  have heval :
      aeval (-(α * x)) (χ.scaleRoots (a : F)) = α ^ r * aeval (-x) χ := by
    rw [← mul_neg, aeval_def, scaleRoots_eval₂_mul, ← aeval_def, hχ]
  have hp : α ^ r = α ^ (r - 1) * α := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  change (-1) ^ r * aeval (-(α * x)) (χ.scaleRoots (a : F)) / (2 * (α * x)) =
    α ^ (r - 1) * ((-1) ^ r * aeval (-x) χ / (2 * x))
  rw [heval, hp, show (2 : E) * (α * x) = (2 * x) * α by ring,
    show (-1) ^ r * ((α ^ (r - 1) * α) * aeval (-x) χ) =
      (α ^ (r - 1) * ((-1) ^ r * aeval (-x) χ)) * α by ring,
    mul_div_mul_right _ _ hα, mul_div_assoc]

open Classical in
/-- The norms of the two symbol entries for a monic irreducible factor of the
characteristic polynomial. When one entry vanishes or there is no root field,
the value is the unit pair, as for the trivial factor of `kpStarSign`. -/
def kpStarFactorNorms (r : ℕ) (χ P : F[X]) : Fˣ × Fˣ :=
  if hP : Irreducible P then
    letI : Fact (Irreducible P) := ⟨hP⟩
    letI : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
    let x := AdjoinRoot.root P
    let y := kpStarSecondEntry r χ x
    if h : x ≠ 0 ∧ y ≠ 0 then
      (normUnits F (AdjoinRoot P) (Units.mk0 x h.1), normUnits F (AdjoinRoot P) (Units.mk0 y h.2))
    else 1
  else 1

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [NeZero (2 : F)] [CharZero F]

/-- Scaling both the polynomial and its factor compares the two star-sign factors by the
quadratic symbol of the scalar against the product of the two entry norms, with the
first norm to the power `r - 1` and the scalar to the power `(r - 1) * deg P`. -/
theorem kpStarSignFactor_scaleRoots (r : ℕ) (χ P : F[X]) (a : Fˣ)
    (hχ : χ.natDegree = r) (hr : 0 < r) (hP : Irreducible P) (hm : P.Monic)
    (hx : AdjoinRoot.root P ≠ 0)
    (hy : letI : Fact (Irreducible P) := ⟨hP⟩
      kpStarSecondEntry r χ (AdjoinRoot.root P) ≠ 0) :
    kpStarSignFactor r (χ.scaleRoots (a : F)) (P.scaleRoots (a : F)) =
      kpStarSignFactor r χ P * hilbertSymbol F a
        ((kpStarFactorNorms r χ P).1 ^ (r - 1) * (kpStarFactorNorms r χ P).2 *
          a ^ ((r - 1) * P.natDegree)) := by
  let Q := P.scaleRoots (a : F)
  let L := AdjoinRoot Q
  let M := AdjoinRoot P
  have hQ : Irreducible Q := irreducible_scaleRoots hP hm a
  let : Fact (Irreducible P) := ⟨hP⟩
  let : Fact (Irreducible Q) := ⟨hQ⟩
  let : FiniteDimensional F M := (AdjoinRoot.powerBasis hP.ne_zero).finite
  let : FiniteDimensional F L := (AdjoinRoot.powerBasis hQ.ne_zero).finite
  let := FiniteExtension.normedField F M
  let := FiniteExtension.valuativeRel F M
  have := FiniteExtension.isLocalField F M
  let := FiniteExtension.normedField F L
  let := FiniteExtension.valuativeRel F L
  have := FiniteExtension.isLocalField F L
  have hM : NeZero (2 : M) :=
    ⟨fun h => two_ne_zero ((algebraMap F M).injective (by rw [map_ofNat, map_zero]; exact h))⟩
  have hL : NeZero (2 : L) :=
    ⟨fun h => two_ne_zero ((algebraMap F L).injective (by rw [map_ofNat, map_zero]; exact h))⟩
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation M) :=
    spectral_hasExtension F M
  let e : L ≃ₐ[F] M := scaleRootsAdjoinRootEquiv P a
  let i : Fˣ →* Mˣ := Units.map (algebraMap F M).toMonoidHom
  have hα : algebraMap F M (a : F) ≠ 0 :=
    (map_ne_zero_iff (algebraMap F M) (algebraMap F M).injective).mpr a.ne_zero
  let X := Units.mk0 (AdjoinRoot.root P) hx
  let Y := Units.mk0 (kpStarSecondEntry r χ (AdjoinRoot.root P)) hy
  have hroot :
      e (AdjoinRoot.root Q) = algebraMap F M (a : F) * AdjoinRoot.root P :=
    scaleRootsAdjoinRootEquiv_root P a
  have hentry : e (kpStarSecondEntry r (χ.scaleRoots (a : F)) (AdjoinRoot.root Q)) =
      algebraMap F M (a : F) ^ (r - 1) * kpStarSecondEntry r χ (AdjoinRoot.root P) := by
    simp only [kpStarSecondEntry, map_div₀, map_mul, map_pow, map_neg, map_one, map_ofNat,
      ← aeval_algHom_apply, hroot]
    exact kpStarSecondEntry_scaleRoots r χ _ a hχ hr
  have hx' : AdjoinRoot.root Q ≠ 0 := fun hz =>
    (mul_ne_zero hα hx) (by rw [← hroot, hz, map_zero])
  have hy' : kpStarSecondEntry r (χ.scaleRoots (a : F)) (AdjoinRoot.root Q) ≠ 0 := fun hz =>
    (mul_ne_zero (pow_ne_zero _ hα) hy) (by rw [← hentry, hz, map_zero])
  let X' := Units.mk0 (AdjoinRoot.root Q) hx'
  let Y' := Units.mk0 (kpStarSecondEntry r (χ.scaleRoots (a : F)) (AdjoinRoot.root Q)) hy'
  have hX' : Units.map e.toRingEquiv.toMonoidHom X' = i a * X := Units.ext hroot
  have hY' : Units.map e.toRingEquiv.toMonoidHom Y' = i a ^ (r - 1) * Y := Units.ext hentry
  have hOld : kpStarSignFactor r χ P = hilbertSymbol M X Y := by
    rw [kpStarSignFactor, dite_eq_left hP]
    exact dite_eq_left (show AdjoinRoot.root P ≠ 0 ∧ _ from ⟨hx, hy⟩)
  have hNew : kpStarSignFactor r (χ.scaleRoots (a : F)) Q = hilbertSymbol L X' Y' := by
    rw [kpStarSignFactor, dite_eq_left hQ]
    exact dite_eq_left (show AdjoinRoot.root Q ≠ 0 ∧ _ from ⟨hx', hy'⟩)
  have hnorms : kpStarFactorNorms r χ P = (normUnits F M X, normUnits F M Y) := by
    rw [kpStarFactorNorms, dite_eq_left hP]
    exact dite_eq_left (show AdjoinRoot.root P ≠ 0 ∧ _ from ⟨hx, hy⟩)
  have hanorm : normUnits F M (i a) = a ^ P.natDegree := by
    apply Units.ext
    change Algebra.norm F (algebraMap F M (a : F)) = (↑(a ^ P.natDegree) : F)
    rw [Algebra.norm_algebraMap, (AdjoinRoot.powerBasis hP.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, Units.val_pow_eq_pow_val]
  have hxNorm : hilbertSymbol M X (i a ^ (r - 1)) =
      hilbertSymbol F a (normUnits F M X ^ (r - 1)) := by
    rw [← i.map_pow]
    change hilbertSymbol M X (Units.map (algebraMap F M).toMonoidHom (a ^ (r - 1))) = _
    rw [hilbertSymbol_algebraMap_right, (hilbertSymbol F _).map_pow, (hilbertSymbol F a).map_pow,
      hilbertSymbol_comm (normUnits F M X) a]
  have hyNorm : hilbertSymbol M (i a) Y = hilbertSymbol F a (normUnits F M Y) := by
    rw [hilbertSymbol_comm (i a) Y]
    exact (hilbertSymbol_algebraMap_right Y a).trans (hilbertSymbol_comm _ _)
  have haNorm : hilbertSymbol M (i a) (i a ^ (r - 1)) =
      hilbertSymbol F a (a ^ ((r - 1) * P.natDegree)) := by
    rw [← i.map_pow]
    change hilbertSymbol M (i a) (Units.map (algebraMap F M).toMonoidHom (a ^ (r - 1))) = _
    rw [hilbertSymbol_algebraMap_right, hanorm, hilbertSymbol_comm (a ^ P.natDegree) (a ^ (r - 1)),
      (hilbertSymbol F (a ^ (r - 1))).map_pow, hilbertSymbol_comm (a ^ (r - 1)) a,
      (hilbertSymbol F a).map_pow a (r - 1), (hilbertSymbol F a).map_pow a ((r - 1) * P.natDegree),
      pow_mul]
  change kpStarSignFactor r (χ.scaleRoots (a : F)) Q = _
  rw [hNew, ← hilbertSymbol_ringEquiv e.toRingEquiv, hX', hY', hOld, hnorms]
  simp only [hilbertSymbol_mul_left, map_mul]
  rw [hxNorm, hyNorm, haNorm]
  ac_rfl

end Factor

end Langlands.KazhdanPatterson
