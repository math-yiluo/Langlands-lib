import Langlands.Covering.KazhdanPatterson.KPStarBlockSign
import Langlands.Covering.KazhdanPatterson.KPStarSignNonvanishing
import Langlands.Covering.KazhdanPatterson.KPStarFactorStability
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.Polynomial LocalClassField LocalField UniqueFactorizationMonoid Classical BlockStar

variable {F : Type} [Field F]

theorem kpRootSumDiscriminant_fin_two (M : Matrix (Fin 2) (Fin 2) F) :
    kpRootSumDiscriminant M = M.trace := by
  let : Unique (KPIndexPair 2) :=
    ⟨⟨⟨(0, 1), by decide⟩⟩, by decide⟩
  rw [kpRootSumDiscriminant, Matrix.det_unique, Matrix.trace_fin_two]
  change kpSkewDerivationMatrix M ⟨(0,1), by decide⟩ ⟨(0,1), by decide⟩ = _
  simp [kpSkewDerivationMatrix]

variable [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem trace_factor {g : GeneralLinear 2 F} (ht : g.val.trace ≠ 0)
    {p : F[X]} (hm : p ∈ normalizedFactors g.val.charpoly) (hn : rootNorm p ≠ 0) :
    kpStarSignFactor 2 g.val.charpoly p = symbol g.val.trace (rootNorm p) := by
  obtain ⟨hi, -, hd⟩ := (Polynomial.mem_normalizedFactors_iff
    (Matrix.charpoly_monic g.val).ne_zero).mp hm
  let : Fact (Irreducible p) := ⟨hi⟩
  let : FiniteDimensional F (AdjoinRoot p) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  let E := AdjoinRoot p
  let x := AdjoinRoot.root p
  rw [rootNorm, dite_eq_left hi] at hn ⊢
  have hx : x ≠ 0 := Algebra.norm_ne_zero_iff.mp hn
  let := FiniteExtension.normedField F E
  let := FiniteExtension.valuativeRel F E
  have := FiniteExtension.isLocalField F E
  have := charZero_of_injective_algebraMap (algebraMap F E).injective
  have hr : aeval x g.val.charpoly = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hd
  have he : kpStarSecondEntry 2 g.val.charpoly x = algebraMap F E g.val.trace := by
    rw [kpStarSecondEntry, div_eq_iff (mul_ne_zero two_ne_zero hx)]
    simp only [Matrix.charpoly_fin_two, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X] at hr ⊢
    linear_combination hr
  have ht' := (map_ne_zero_iff _ (algebraMap F E).injective).mpr ht
  rw [kpStarSignFactor_eq_entrySign 2 _ _ hi (AlgEquiv.refl : E ≃ₐ[F] E)]
  change kpQuadraticEntrySign x (kpStarSecondEntry 2 g.val.charpoly x) = _
  rw [he, kpQuadraticEntrySign, dite_eq_left ⟨hx, ht'⟩, ← symbol_units, Units.val_mk0, Units.val_mk0,
    symbol_comm hx ht', symbol_norm E _ _ ht hx]

/-- The even-degree sign in rank two depends on the trace and determinant alone. -/
def KPRankTwoTraceSignStatement : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n : ℕ}, n ≠ 0 → Even n → ∀ g : GeneralLinear 2 K,
    JacquetLanglands.IsRegularSemisimple (g ^ n) →
      kpStarSign g = kpQuadraticEntrySign (-g.val.det) g.val.trace

theorem kpRankTwoTraceSign : KPRankTwoTraceSignStatement := by
  intro K _ _ _ _ _ n hn he g hg
  have hR := (kpStarSignNonvanishing hn he g hg).1
  rw [kpRootSumDiscriminant_fin_two] at hR
  have hd : detRoots g.val.charpoly = g.val.det := (spectral_matrix g he hg).2.det
  have h0 : ∀ p ∈ normalizedFactors g.val.charpoly, rootNorm p ≠ 0 := by
    intro p hp h
    apply g.det_ne_zero
    rw [← hd]
    exact Multiset.prod_eq_zero_iff.mpr (Multiset.mem_map.mpr ⟨p,hp,h⟩)
  have hh : ((normalizedFactors g.val.charpoly).map (kpStarSignFactor 2 g.val.charpoly)).prod =
      symbol g.val.trace g.val.det := by
    conv_rhs => rw [← hd, detRoots, symbol_multiset _ _ _ hR h0]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun p hp => trace_factor hR hp (h0 p hp))
  simp only [kpStarSign, kpRootSumDiscriminant_fin_two, hh, dite_eq_left hR,
    kpQuadraticEntrySign, dite_eq_left (And.intro (neg_ne_zero.mpr g.det_ne_zero) hR)]
  rw [← symbol_units, ← symbol_units, Units.val_mk0, Units.val_mk0, Units.val_neg, Units.val_one,
    symbol_comm (neg_ne_zero.mpr one_ne_zero) hR, ← symbol_mul _ _ _ hR g.det_ne_zero (by simp),
    mul_neg_one, symbol_comm hR (neg_ne_zero.mpr g.det_ne_zero)]

end Langlands.KazhdanPatterson
