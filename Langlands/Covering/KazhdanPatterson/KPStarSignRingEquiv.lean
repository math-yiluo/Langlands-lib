import Langlands.Covering.KazhdanPatterson.KPStarSignScaleRoots
import Langlands.Covering.KazhdanPatterson.CoverRingEquivTransport

/-! # The star sign under isomorphisms of fields -/

namespace Langlands.KazhdanPatterson

open Polynomial UniqueFactorizationMonoid LocalClassField

variable {F E : Type} [Field F] [Field E] (e : F ≃+* E)

open Classical in
private theorem normalizedFactors_ringEquiv {P : F[X]} (hm : P.Monic) :
    normalizedFactors (P.map e.toRingHom) = (normalizedFactors P).map (Polynomial.map e.toRingHom) := by
  classical
  let s := normalizedFactors P
  have hp : s.prod = P := (prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self
  change normalizedFactors (P.map e.toRingHom) = s.map _
  rw [← hp, Polynomial.map_multiset_prod, normalizedFactors_prod_eq]
  · rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro Q hQ
    exact (((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hQ).2.1.map e.toRingHom).normalize_eq_self
  · intro R hR
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hR
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e)).mpr
      ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hQ).1

private theorem kpRootSumDiscriminant_map {r : ℕ} (g : Matrix (Fin r) (Fin r) F) :
    kpRootSumDiscriminant (g.map e.toRingHom) = e (kpRootSumDiscriminant g) := by
  change _ = e.toRingHom _
  rw [kpRootSumDiscriminant, kpRootSumDiscriminant, RingHom.map_det]
  congr 1
  ext p q
  change _ = e.toRingHom (kpSkewDerivationMatrix g p q)
  simp only [kpSkewDerivationMatrix, Matrix.map_apply]
  split_ifs <;> simp

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero (2 : F)]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [NeZero (2 : E)]

/-- The quadratic norm equation is invariant under a field isomorphism. -/
theorem kpQuadraticSymbol_ringEquiv (a b : Fˣ) :
    hilbertSymbol E (Units.map e.toMonoidHom a) (Units.map e.toMonoidHom b) = hilbertSymbol F a b := by
  have h : hilbertSymbol E (Units.map e.toMonoidHom a) (Units.map e.toMonoidHom b) = 1 ↔
      hilbertSymbol F a b = 1 := by
    rw [hilbertSymbol_eq_one_iff, hilbertSymbol_eq_one_iff]
    constructor
    · rintro ⟨u, v, huv⟩
      refine ⟨e.symm u, e.symm v, e.injective ?_⟩
      rw [map_sub, map_pow, map_mul, map_pow, e.apply_symm_apply, e.apply_symm_apply]
      exact huv
    · rintro ⟨u, v, huv⟩
      refine ⟨e u, e v, ?_⟩
      change e u ^ 2 - e (a : F) * e v ^ 2 = e (b : F)
      simpa only [map_sub, map_pow, map_mul] using congrArg e huv
  generalize hilbertSymbol E _ _ = x, hilbertSymbol F _ _ = y at h ⊢
  rcases Int.units_eq_one_or x with hx | hx
  · exact hx.trans (h.mp hx).symm
  rcases Int.units_eq_one_or y with hy | hy
  · exact (h.mpr hy).trans hy.symm
  exact hx.trans hy.symm

open Classical in
private theorem symbol_entries_map (x y : F) (z w : E) (hx : e x = z) (hy : e y = w) :
    (if h : z ≠ 0 ∧ w ≠ 0 then hilbertSymbol E (Units.mk0 z h.1) (Units.mk0 w h.2) else 1) =
    (if h : x ≠ 0 ∧ y ≠ 0 then hilbertSymbol F (Units.mk0 x h.1) (Units.mk0 y h.2) else 1) := by
  subst z w
  by_cases h : x ≠ 0 ∧ y ≠ 0
  · rw [dite_eq_left ⟨(map_ne_zero e).mpr h.1, (map_ne_zero e).mpr h.2⟩, dite_eq_left h]
    have H := kpQuadraticSymbol_ringEquiv e (Units.mk0 x h.1) (Units.mk0 y h.2)
    rw [← H]
    congr 1
    exact Units.ext rfl
  · rw [dite_eq_right (by simpa only [_root_.map_ne_zero] using h), dite_eq_right h]

/-- A factor of the star sign passes to the corresponding root field. -/
theorem kpStarSignFactor_ringEquiv (r : ℕ) (χ P : F[X]) (hP : Irreducible P) :
    kpStarSignFactor r (χ.map e.toRingHom) (P.map e.toRingHom) = kpStarSignFactor r χ P := by
  let Q := P.map e.toRingHom
  have hQ : Irreducible Q := (MulEquiv.irreducible_iff (Polynomial.mapEquiv e)).mpr hP
  let : Fact (Irreducible P) := ⟨hP⟩
  let : Fact (Irreducible Q) := ⟨hQ⟩
  let : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  let : FiniteDimensional E (AdjoinRoot Q) := (AdjoinRoot.powerBasis hQ.ne_zero).finite
  let := LocalField.FiniteExtension.normedField F (AdjoinRoot P)
  let := LocalField.FiniteExtension.valuativeRel F (AdjoinRoot P)
  have := LocalField.FiniteExtension.isLocalField F (AdjoinRoot P)
  let := LocalField.FiniteExtension.normedField E (AdjoinRoot Q)
  let := LocalField.FiniteExtension.valuativeRel E (AdjoinRoot Q)
  have := LocalField.FiniteExtension.isLocalField E (AdjoinRoot Q)
  have : NeZero (2 : AdjoinRoot P) :=
    ⟨fun h => two_ne_zero ((algebraMap F (AdjoinRoot P)).injective (by rw [map_ofNat, map_zero]; exact h))⟩
  have : NeZero (2 : AdjoinRoot Q) :=
    ⟨fun h => two_ne_zero ((algebraMap E (AdjoinRoot Q)).injective (by rw [map_ofNat, map_zero]; exact h))⟩
  let j := AdjoinRoot.mapRingEquiv e P Q (Associated.refl _)
  have hroot : j (AdjoinRoot.root P) = AdjoinRoot.root Q := AdjoinRoot.map_root e.toRingHom P Q (dvd_refl _)
  have hc : j.toRingHom.comp (algebraMap F (AdjoinRoot P)) =
      (algebraMap E (AdjoinRoot Q)).comp e.toRingHom := by
    ext x
    exact AdjoinRoot.map_of e.toRingHom P Q (dvd_refl _) x
  have hv : j (aeval (-AdjoinRoot.root P) χ) = aeval (-AdjoinRoot.root Q) (χ.map e.toRingHom) := by
    change j.toRingHom (aeval _ χ) = _
    rw [aeval_def, aeval_def, hom_eval₂, hc, eval₂_map, map_neg]
    rw [show j.toRingHom (AdjoinRoot.root P) = _ from hroot]
  rw [kpStarSignFactor, dite_eq_left hQ, kpStarSignFactor, dite_eq_left hP]
  apply symbol_entries_map j _ _ _ _ hroot
  rw [map_div₀, map_mul, map_pow, map_neg, map_one, hv, map_mul, map_ofNat, hroot]

/-- Transport of the sign entering the star map for even degree. -/
def KPStarSignRingEquivStatement : Prop :=
  ∀ (F E : Type) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero (2 : F)]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [NeZero (2 : E)]
    (e : F ≃+* E) (r : ℕ) (g : GeneralLinear r F),
    kpStarSign (generalLinearRingEquiv e g) = kpStarSign g

/-- Compare the normalized factorizations with multiplicity and the determinant on
skew-symmetric matrices. -/
theorem kpStarSign_ringEquiv : KPStarSignRingEquivStatement := by
  intro F E _ _ _ _ _ _ _ _ _ _ e r g
  classical
  let A : Matrix (Fin r) (Fin r) F := g
  have hA : (generalLinearRingEquiv e g : Matrix (Fin r) (Fin r) E) = A.map e.toRingHom := rfl
  unfold kpStarSign
  dsimp only
  rw [hA, Matrix.charpoly_map, normalizedFactors_ringEquiv e (Matrix.charpoly_monic A),
    Multiset.map_map, kpRootSumDiscriminant_map]
  apply congrArg₂ (· * ·)
  · apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro P hP
    exact kpStarSignFactor_ringEquiv e r A.charpoly P
      ((Polynomial.mem_normalizedFactors_iff (Matrix.charpoly_monic A).ne_zero).mp hP).1
  · by_cases h : kpRootSumDiscriminant A ≠ 0
    · rw [dite_eq_left ((_root_.map_ne_zero e).mpr h), dite_eq_left h]
      have hm : Units.map e.toMonoidHom (-1) = -1 := Units.ext (by
        change e (-1) = -1
        rw [map_neg, map_one])
      have hR : Units.map e.toMonoidHom (Units.mk0 _ h) =
          Units.mk0 _ ((_root_.map_ne_zero e).mpr h) := Units.ext rfl
      rw [← hm, ← hR]
      exact kpQuadraticSymbol_ringEquiv e _ _
    · rw [dite_eq_right (mt (_root_.map_ne_zero e).mp h), dite_eq_right h]

end Langlands.KazhdanPatterson
