import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetCompact

/-! # Finite expansions of compact data of cusp-form products

The compact datum of a finite combination of products of cusp forms, or of their archimedean
Whittaker coefficients, is a finite combination of such products with coefficients
`∫ a(κ k_∞) α(κ₁⁻¹) β(κ₂⁻¹) dκ` built from continuous expansions of compact orbits. See the paired
Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

universe u

open scoped Classical

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet

open MeasureTheory NumberField AdelicBlockParabolic Automorphic
open RankinSelbergGlobal (IsStandardAdditiveCharacter)
open RankinSelbergGlobal.ArchimedeanWhittakerEvaluation (coefficient coefficient_compact)

variable {F : Type u} [Field F] [NumberField F]

private local instance (m : ℕ) : AddCommGroup (RationalInvariantFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (ContinuousRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F m) :=
  Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (AutomorphicForms F m) := Submodule.addCommGroup _
private local instance (m : ℕ) : AddCommGroup (StableAutomorphicFunctions F m) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

section Expansion

variable {n : ℕ}

/-- A continuous expansion of the compact orbit of a realized vector. -/
structure CompactExpansion (S : OperatorRealization F n) (x : S.Space) where
  /-- The number of terms. -/
  size : ℕ
  /-- The vectors of the expansion. -/
  vec : Fin size → S.Space
  /-- The coefficients. -/
  coeff : Fin size → standardInfiniteCompact F n → ℂ
  continuous_coeff : ∀ i, Continuous (coeff i)
  mem : ∀ i, vec i ∈ FiniteVectors.orbitSpan S.compactRepresentation x
  eq : ∀ k, S.compactRepresentation k x = ∑ i, coeff i k • vec i

/-- A chosen continuous expansion of a compact orbit. -/
def compactExpansion (S : OperatorRealization F n) (x : S.Space) : CompactExpansion S x :=
  let h := exists_compact_expansion S x
  { size := h.choose
    vec := h.choose_spec.choose
    coeff := h.choose_spec.choose_spec.choose
    continuous_coeff := h.choose_spec.choose_spec.choose_spec.1
    mem := h.choose_spec.choose_spec.choose_spec.2.1
    eq := h.choose_spec.choose_spec.choose_spec.2.2 }

theorem CompactExpansion.evaluate_mul {S : OperatorRealization F n} {x : S.Space}
    (E : CompactExpansion S x) (k : standardInfiniteCompact F n) (g : AdelicGL F n) :
    ContinuousRationalFunctions.evaluate F n (S.toContinuous x) (g * AdelicGL.ofInfinite F n k.val) =
      ∑ i, E.coeff i k * ContinuousRationalFunctions.evaluate F n (S.toContinuous (E.vec i)) g := by
  rw [← OperatorRealization.evaluate_compactRepresentation, E.eq k, map_sum]
  simp only [map_smul]
  change (∑ i, E.coeff i k • S.toContinuous (E.vec i)).val.val g = _
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

end Expansion

section Coefficient

variable [CompactSpace (AdeleQuotient F)] {n : ℕ}

theorem CompactExpansion.coefficient_mul {T : CuspidalOperatorRealization F n}
    {x : T.Space} (E : CompactExpansion T.realization x) (ψ : AddChar (Adeles F) ℂ)
    (hψ : IsStandardAdditiveCharacter F ψ) (k : standardInfiniteCompact F (n + 1))
    (g : InfiniteAdelicGL F (n + 1)) :
    (coefficient T ψ hψ 1 x).val (g * k.val) =
      ∑ i, E.coeff i k * (coefficient T ψ hψ 1 (E.vec i)).val g := by
  have h := congrArg (fun f : ArchimedeanGL.SmoothFunctions F (n + 1) => f.val g)
    (coefficient_compact T ψ hψ 1 k x)
  simp only [ArchimedeanGL.smoothRightAction_apply] at h
  rw [← h, E.eq k, map_sum]
  simp only [map_smul]
  change (∑ i, E.coeff i k • coefficient T ψ hψ 1 (E.vec i)).val g = _
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end Coefficient

section Pairs

variable [CompactSpace (AdeleQuotient F)] {r t : ℕ}

/-- The block of `κ ∈ K_(M,∞)` of size `r + 1`. -/
def compactBlock₁ (κ : compactLevi F r t) : standardInfiniteCompact F (r + 1) :=
  ⟨κ.val (0 : Fin 2), κ.property (0 : Fin 2)⟩

/-- The block of `κ ∈ K_(M,∞)` of size `t + 1`. -/
def compactBlock₂ (κ : compactLevi F r t) : standardInfiniteCompact F (t + 1) :=
  ⟨κ.val (1 : Fin 2), κ.property (1 : Fin 2)⟩

/-- The product `m ↦ x(m₁) y(m₂)` of a cusp form of `T` and one of a second realization
`T₂`, on the adelic Levi. -/
def pairFunction (T : CuspidalOperatorRealization F r) (T₂ : CuspidalOperatorRealization F t)
    (x : T.Space) (y : T₂.Space) (m : FullLevi F (blockShape r t)) : ℂ :=
  ContinuousRationalFunctions.evaluate F (r + 1) (T.realization.toContinuous x) (m (0 : Fin 2)) *
    ContinuousRationalFunctions.evaluate F (t + 1) (T₂.realization.toContinuous y) (m (1 : Fin 2))

/-- The product `m ↦ W_x(m_(1,∞)) W_y(m_(2,∞))` of archimedean Whittaker coefficients, on the
adelic Levi. -/
def pairWhittaker (T : CuspidalOperatorRealization F r) (T₂ : CuspidalOperatorRealization F t)
    (ψ : AddChar (Adeles F) ℂ) (hψ : IsStandardAdditiveCharacter F ψ)
    (x : T.Space) (y : T₂.Space) (m : FullLevi F (blockShape r t)) : ℂ :=
  (coefficient T ψ hψ 1 x).val (AdelicGL.infinite F (r + 1) (m (0 : Fin 2))) *
    (coefficient T₂ ψ hψ 1 y).val (AdelicGL.infinite F (t + 1) (m (1 : Fin 2)))

end Pairs

section Translates

variable [CompactSpace (AdeleQuotient F)] {r t : ℕ}
  {T : CuspidalOperatorRealization F r} {T₂ : CuspidalOperatorRealization F t}

/-- The first block of an adelic Levi element. -/
def levi₁ (m : FullLevi F (blockShape r t)) : AdelicGL F (r + 1) := m (0 : Fin 2)

/-- The second block of an adelic Levi element. -/
def levi₂ (m : FullLevi F (blockShape r t)) : AdelicGL F (t + 1) := m (1 : Fin 2)

/-- The first block of a finite adelic Levi element. -/
def finLevi₁ (z : FiniteLevi F (blockShape r t)) : FiniteAdelicGL F (r + 1) := z (0 : Fin 2)

/-- The second block of a finite adelic Levi element. -/
def finLevi₂ (z : FiniteLevi F (blockShape r t)) : FiniteAdelicGL F (t + 1) := z (1 : Fin 2)

omit [CompactSpace (AdeleQuotient F)] in
theorem levi₁_mul_compact (m : FullLevi F (blockShape r t)) (κ : compactLevi F r t) :
    levi₁ (m * AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1) =
      levi₁ m * AdelicGL.ofInfinite F (r + 1)
        ((compactBlock₁ κ)⁻¹ : standardInfiniteCompact F (r + 1)).val :=
  rfl

omit [CompactSpace (AdeleQuotient F)] in
theorem levi₂_mul_compact (m : FullLevi F (blockShape r t)) (κ : compactLevi F r t) :
    levi₂ (m * AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1) =
      levi₂ m * AdelicGL.ofInfinite F (t + 1)
        ((compactBlock₂ κ)⁻¹ : standardInfiniteCompact F (t + 1)).val :=
  rfl

omit [CompactSpace (AdeleQuotient F)] in
theorem levi₁_mul_finite (m : FullLevi F (blockShape r t)) (z : FiniteLevi F (blockShape r t)) :
    levi₁ (m * AdelicBlockParabolic.leviPair F (blockShape r t) 1 z) =
      levi₁ m * AdelicGL.ofFinite F (r + 1) (finLevi₁ z) :=
  rfl

omit [CompactSpace (AdeleQuotient F)] in
theorem levi₂_mul_finite (m : FullLevi F (blockShape r t)) (z : FiniteLevi F (blockShape r t)) :
    levi₂ (m * AdelicBlockParabolic.leviPair F (blockShape r t) 1 z) =
      levi₂ m * AdelicGL.ofFinite F (t + 1) (finLevi₂ z) :=
  rfl

omit [CompactSpace (AdeleQuotient F)] in
theorem infinite_levi₁_mul_compact (m : FullLevi F (blockShape r t)) (κ : compactLevi F r t) :
    AdelicGL.infinite F (r + 1) (levi₁ (m * AdelicBlockParabolic.leviPair F (blockShape r t)
        κ.val⁻¹ 1)) =
      AdelicGL.infinite F (r + 1) (levi₁ m) *
        ((compactBlock₁ κ)⁻¹ : standardInfiniteCompact F (r + 1)).val := by
  rw [levi₁_mul_compact, map_mul, AdelicGL.ofInfinite_eq_pair, AdelicGL.infinite_pair]

omit [CompactSpace (AdeleQuotient F)] in
theorem infinite_levi₂_mul_compact (m : FullLevi F (blockShape r t)) (κ : compactLevi F r t) :
    AdelicGL.infinite F (t + 1) (levi₂ (m * AdelicBlockParabolic.leviPair F (blockShape r t)
        κ.val⁻¹ 1)) =
      AdelicGL.infinite F (t + 1) (levi₂ m) *
        ((compactBlock₂ κ)⁻¹ : standardInfiniteCompact F (t + 1)).val := by
  rw [levi₂_mul_compact, map_mul, AdelicGL.ofInfinite_eq_pair, AdelicGL.infinite_pair]

theorem pairFunction_eq (x : T.Space) (y : T₂.Space)
    (m : FullLevi F (blockShape r t)) :
    pairFunction T T₂ x y m =
      ContinuousRationalFunctions.evaluate F (r + 1) (T.realization.toContinuous x) (levi₁ m) *
        ContinuousRationalFunctions.evaluate F (t + 1)
          (T₂.realization.toContinuous y) (levi₂ m) :=
  rfl

theorem pairWhittaker_eq (ψ : AddChar (Adeles F) ℂ) (hψ : IsStandardAdditiveCharacter F ψ)
    (x : T.Space) (y : T₂.Space) (m : FullLevi F (blockShape r t)) :
    pairWhittaker T T₂ ψ hψ x y m =
      (coefficient T ψ hψ 1 x).val (AdelicGL.infinite F (r + 1) (levi₁ m)) *
        (coefficient T₂ ψ hψ 1 y).val (AdelicGL.infinite F (t + 1) (levi₂ m)) :=
  rfl

/-- The archimedean compact translates of a product of cusp forms, expanded. -/
theorem pairFunction_mul_compact (x : T.Space) (y : T₂.Space)
    (E₁ : CompactExpansion T.realization x) (E₂ : CompactExpansion T₂.realization y)
    (κ : compactLevi F r t) (m : FullLevi F (blockShape r t)) :
    pairFunction T T₂ x y (m * AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1) =
      ∑ i, ∑ j, (E₁.coeff i (compactBlock₁ κ)⁻¹ * E₂.coeff j (compactBlock₂ κ)⁻¹) *
        pairFunction T T₂ (E₁.vec i) (E₂.vec j) m := by
  have h₁ := E₁.evaluate_mul (compactBlock₁ κ)⁻¹ (levi₁ m)
  have h₂ := E₂.evaluate_mul (compactBlock₂ κ)⁻¹ (levi₂ m)
  rw [← levi₁_mul_compact] at h₁
  rw [← levi₂_mul_compact] at h₂
  have h := congrArg₂ (· * ·) h₁ h₂
  refine h.trans ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pairFunction_eq]
  ring

/-- The archimedean compact translates of a product of archimedean Whittaker coefficients,
expanded with the same coefficients. -/
theorem pairWhittaker_mul_compact (ψ : AddChar (Adeles F) ℂ)
    (hψ : IsStandardAdditiveCharacter F ψ) (x : T.Space) (y : T₂.Space)
    (E₁ : CompactExpansion T.realization x) (E₂ : CompactExpansion T₂.realization y)
    (κ : compactLevi F r t) (m : FullLevi F (blockShape r t)) :
    pairWhittaker T T₂ ψ hψ x y (m * AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1) =
      ∑ i, ∑ j, (E₁.coeff i (compactBlock₁ κ)⁻¹ * E₂.coeff j (compactBlock₂ κ)⁻¹) *
        pairWhittaker T T₂ ψ hψ (E₁.vec i) (E₂.vec j) m := by
  have h₁ := E₁.coefficient_mul ψ hψ (compactBlock₁ κ)⁻¹ (AdelicGL.infinite F (r + 1) (levi₁ m))
  have h₂ := E₂.coefficient_mul ψ hψ (compactBlock₂ κ)⁻¹ (AdelicGL.infinite F (t + 1) (levi₂ m))
  rw [← infinite_levi₁_mul_compact] at h₁
  rw [← infinite_levi₂_mul_compact] at h₂
  have h := congrArg₂ (· * ·) h₁ h₂
  refine h.trans ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pairWhittaker_eq]
  ring

/-- Finite translates of products of cusp forms. -/
theorem pairFunction_mul_finite (x : T.Space) (y : T₂.Space)
    (z : FiniteLevi F (blockShape r t)) (m : FullLevi F (blockShape r t)) :
    pairFunction T T₂ x y (m * AdelicBlockParabolic.leviPair F (blockShape r t) 1 z) =
      pairFunction T T₂ (T.realization.finiteRepresentation (finLevi₁ z) x)
        (T₂.realization.finiteRepresentation (finLevi₂ z) y) m := by
  have h₁ := (OperatorRealization.evaluate_finiteRepresentation T.realization (finLevi₁ z) x
    (levi₁ m)).symm
  have h₂ := (OperatorRealization.evaluate_finiteRepresentation T₂.realization
    (finLevi₂ z) y (levi₂ m)).symm
  rw [← levi₁_mul_finite] at h₁
  rw [← levi₂_mul_finite] at h₂
  exact congrArg₂ (· * ·) h₁ h₂

end Translates

section Datum

variable [CompactSpace (AdeleQuotient F)] {r t : ℕ}
  {T : CuspidalOperatorRealization F r} {T₂ : CuspidalOperatorRealization F t}

omit [CompactSpace (AdeleQuotient F)] [NumberField F] in
theorem continuous_compactBlock₁_inv :
    Continuous (fun κ : compactLevi F r t => (compactBlock₁ κ)⁻¹) :=
  continuous_inv.comp (((continuous_apply (0 : Fin 2)).comp continuous_subtype_val).subtype_mk _)

omit [CompactSpace (AdeleQuotient F)] [NumberField F] in
theorem continuous_compactBlock₂_inv :
    Continuous (fun κ : compactLevi F r t => (compactBlock₂ κ)⁻¹) :=
  continuous_inv.comp (((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).subtype_mk _)

omit [CompactSpace (AdeleQuotient F)] [NumberField F] in
/-- Continuous functions on `K_(M,∞)` are integrable for its Haar probability measure. -/
theorem integrable_compactLeviHaar {f : compactLevi F r t → ℂ} (hf : Continuous f) :
    (letI : MeasurableSpace (compactLevi F r t) := borel _
    Integrable f (compactLeviHaar F r t)) := by
  letI : MeasurableSpace (compactLevi F r t) := borel _
  haveI : BorelSpace (compactLevi F r t) := ⟨rfl⟩
  haveI : (compactLeviHaar F r t).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The coefficients `∫ a(κ k_∞) α_i(κ₁⁻¹) β_j(κ₂⁻¹) dκ` of the expansion of a compact datum. -/
def compactCoefficient (a : InfiniteAdelicGL F (r + t + 2) → ℂ) {x : T.Space} {y : T₂.Space}
    (E₁ : CompactExpansion T.realization x) (E₂ : CompactExpansion T₂.realization y)
    (i : Fin E₁.size) (j : Fin E₂.size) (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)) : ℂ :=
  letI : MeasurableSpace (compactLevi F r t) := borel _
  ∫ κ, a (compactLeviEmbedding κ *
      (AdelicGL.infinite F (r + t + 2) k.val)) *
    (E₁.coeff i (compactBlock₁ κ)⁻¹ * E₂.coeff j (compactBlock₂ κ)⁻¹) ∂(compactLeviHaar F r t)

theorem integrable_compactCoefficient (a : InfiniteAdelicGL F (r + t + 2) → ℂ)
    (ha : Continuous a) {x : T.Space} {y : T₂.Space}
    (E₁ : CompactExpansion T.realization x) (E₂ : CompactExpansion T₂.realization y)
    (i : Fin E₁.size) (j : Fin E₂.size) (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)) :
    (letI : MeasurableSpace (compactLevi F r t) := borel _
    Integrable (fun κ : compactLevi F r t => a (compactLeviEmbedding κ *
      (AdelicGL.infinite F (r + t + 2) k.val)) *
    (E₁.coeff i (compactBlock₁ κ)⁻¹ * E₂.coeff j (compactBlock₂ κ)⁻¹)) (compactLeviHaar F r t)) :=
  integrable_compactLeviHaar ((ha.comp (continuous_compactLeviEmbedding.mul
    continuous_const)).mul (((E₁.continuous_coeff i).comp continuous_compactBlock₁_inv).mul
      ((E₂.continuous_coeff j).comp continuous_compactBlock₂_inv)))

end Datum

section DatumExpansion

variable [CompactSpace (AdeleQuotient F)] {r t : ℕ}
  {T : CuspidalOperatorRealization F r} {T₂ : CuspidalOperatorRealization F t}

/-- The integrand of a compact datum, expanded along compact expansions of `x` and `y`, for a
function `p` of the Levi with the same compact translation law as `pairFunction`. -/
theorem integrand_expand (a : InfiniteAdelicGL F (r + t + 2) → ℂ) {x : T.Space} {y : T₂.Space}
    (E₁ : CompactExpansion T.realization x) (E₂ : CompactExpansion T₂.realization y)
    (K : InfiniteAdelicGL F (r + t + 2)) (w : FullLevi F (blockShape r t) → ℂ)
    (e : Fin E₁.size → Fin E₂.size → FullLevi F (blockShape r t) → ℂ)
    (hw : ∀ κ m, w (m * AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1) =
      ∑ i, ∑ j, (E₁.coeff i (compactBlock₁ κ)⁻¹ * E₂.coeff j (compactBlock₂ κ)⁻¹) * e i j m)
    (m : FullLevi F (blockShape r t)) :
    (fun κ : compactLevi F r t => a (compactLeviEmbedding κ * K) *
        w (m * AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1)) =
      fun κ => ∑ i, ∑ j, (a (compactLeviEmbedding κ * K) *
        (E₁.coeff i (compactBlock₁ κ)⁻¹ * E₂.coeff j (compactBlock₂ κ)⁻¹)) * e i j m := by
  funext κ
  rw [hw κ m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Expansion of a compact datum whose function has the compact translation law of
`pairFunction x y`. -/
theorem compactDatum_expand (a : InfiniteAdelicGL F (r + t + 2) → ℂ) (ha : Continuous a)
    {x : T.Space} {y : T₂.Space}
    (E₁ : CompactExpansion T.realization x) (E₂ : CompactExpansion T₂.realization y)
    (w : FullLevi F (blockShape r t) → ℂ)
    (e : Fin E₁.size → Fin E₂.size → FullLevi F (blockShape r t) → ℂ)
    (hw : ∀ κ m, w (m * AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1) =
      ∑ i, ∑ j, (E₁.coeff i (compactBlock₁ κ)⁻¹ * E₂.coeff j (compactBlock₂ κ)⁻¹) * e i j m)
    (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)) (m : FullLevi F (blockShape r t)) :
    compactDatum a w k m = ∑ i, ∑ j, compactCoefficient a E₁ E₂ i j k * e i j m := by
  letI : MeasurableSpace (compactLevi F r t) := borel _
  unfold compactDatum
  rw [integrand_expand a E₁ E₂ _ w e hw m, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_mul_const]
      rfl
    · intro j _
      exact (integrable_compactCoefficient a ha E₁ E₂ i j k).mul_const _
  · intro i _
    exact integrable_finsetSum _ fun j _ =>
      (integrable_compactCoefficient a ha E₁ E₂ i j k).mul_const _

/-- The integrand of a compact datum of a product of cusp forms is integrable. -/
theorem integrable_integrand_expand (a : InfiniteAdelicGL F (r + t + 2) → ℂ) (ha : Continuous a)
    {x : T.Space} {y : T₂.Space}
    (E₁ : CompactExpansion T.realization x) (E₂ : CompactExpansion T₂.realization y)
    (w : FullLevi F (blockShape r t) → ℂ)
    (e : Fin E₁.size → Fin E₂.size → FullLevi F (blockShape r t) → ℂ)
    (hw : ∀ κ m, w (m * AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1) =
      ∑ i, ∑ j, (E₁.coeff i (compactBlock₁ κ)⁻¹ * E₂.coeff j (compactBlock₂ κ)⁻¹) * e i j m)
    (k : PrimitiveAdelicHeight.standardCompact F (r + t + 2)) (m : FullLevi F (blockShape r t)) :
    (letI : MeasurableSpace (compactLevi F r t) := borel _
    Integrable (fun κ : compactLevi F r t => a (compactLeviEmbedding κ *
        (AdelicGL.infinite F (r + t + 2) k.val)) *
      w (m * AdelicBlockParabolic.leviPair F (blockShape r t) κ.val⁻¹ 1))
      (compactLeviHaar F r t)) := by
  letI : MeasurableSpace (compactLevi F r t) := borel _
  rw [integrand_expand a E₁ E₂ _ w e hw m]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_compactCoefficient a ha E₁ E₂ i j k).mul_const _

end DatumExpansion

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet
