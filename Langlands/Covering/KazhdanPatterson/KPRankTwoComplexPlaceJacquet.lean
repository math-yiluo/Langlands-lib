import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerCharacterScaling
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerTestSections

/-! # Local Jacquet integrals at a complex place of the rank-two example

Local Jacquet integrals under left translation and scaling of the character, the genuine
extension of a function on `GL_r(ℂ)` through a splitting of the cover at a complex place, and the
archimedean local Jacquet integral of the rank-two Whittaker product expansion in the coordinate
of the upper root. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory

/-- A left equivariance `f₀(η g) = c f₀(g)` of the section moves out of the local Jacquet
integral: the integral at `η` is `c` times the integral at `1`. -/
theorem kpRankTwoWhittakerLocalJacquetIntegral_left_mul {F : Type*} [Field F]
    [MeasurableSpace F] {E : Type*} [Group E] (u : Multiplicative F →* E)
    (ψ : AddChar F Circle) (μ : Measure F) (f₀ : E → ℂ) (η w₀ h : E) (c : ℂ)
    (hη : ∀ g, f₀ (η * g) = c * f₀ g) :
    kpRankTwoWhittakerLocalJacquetIntegral u ψ μ f₀ η w₀ h =
      c * kpRankTwoWhittakerLocalJacquetIntegral u ψ μ f₀ 1 w₀ h := by
  unfold kpRankTwoWhittakerLocalJacquetIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h1 : η * w₀ * u (Multiplicative.ofAdd x) * h =
      η * (1 * w₀ * u (Multiplicative.ofAdd x) * h) := by
    group
  change ((ψ (-x) : Circle) : ℂ) * f₀ (η * w₀ * u (Multiplicative.ofAdd x) * h) =
    c * (((ψ (-x) : Circle) : ℂ) * f₀ (1 * w₀ * u (Multiplicative.ofAdd x) * h))
  rw [h1, hη]
  ring

/-- Left translation and scaling together: under the hypotheses of
`kpRankTwoWhittakerLocalJacquetIntegral_scale`, and `f₀(η g) = c' f₀(g)`, the Jacquet integral
at `η` and `m⁻¹ h` for the character `x ↦ ψ(a x)` is `c' c cμ` times the integral at `1` and `h`
for `ψ`. -/
theorem kpRankTwoWhittakerLocalJacquetIntegral_left_mul_scale {F : Type*} [Field F]
    [MeasurableSpace F] [MeasurableMul F] {E : Type*} [Group E] (u : Multiplicative F →* E)
    (ψ : AddChar F Circle) (μ : Measure F) (f₀ : E → ℂ) (η w₀ m h : E) {a : F} (ha : a ≠ 0)
    (hconj : ∀ x : F, m * u (Multiplicative.ofAdd x) * m⁻¹ = u (Multiplicative.ofAdd (a * x)))
    (c' : ℂ) (hη : ∀ g, f₀ (η * g) = c' * f₀ g)
    (c : ℂ) (hf : ∀ g, f₀ (w₀ * m⁻¹ * w₀⁻¹ * g) = c * f₀ g)
    (cμ : ENNReal) (hμ : μ.map (a * ·) = cμ • μ) :
    kpRankTwoWhittakerLocalJacquetIntegral u (ψ.compAddMonoidHom (AddMonoidHom.mulLeft a)) μ f₀
        η w₀ (m⁻¹ * h) =
      c' * c * cμ.toReal * kpRankTwoWhittakerLocalJacquetIntegral u ψ μ f₀ 1 w₀ h := by
  rw [kpRankTwoWhittakerLocalJacquetIntegral_left_mul u _ μ f₀ η w₀ _ c' hη,
    kpRankTwoWhittakerLocalJacquetIntegral_scale u ψ μ f₀ w₀ m h ha hconj c hf cμ hμ]
  ring

/-- Multiplication by a nonzero element rescales an additive Haar measure on a second countable
locally compact topological field by a finite nonzero factor. -/
theorem exists_map_mulLeft_eq_smul {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalDivisionRing F] [LocallyCompactSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure] {a : F} (ha : a ≠ 0) :
    ∃ cμ : ENNReal, cμ ≠ 0 ∧ cμ ≠ ⊤ ∧ μ.map (a * ·) = cμ • μ := by
  let e : F ≃+ F :=
    { toFun := (a * ·)
      invFun := (a⁻¹ * ·)
      left_inv := fun x => by simp [ha]
      right_inv := fun x => by simp [ha]
      map_add' := fun x y => mul_add a x y }
  have he : Continuous e := continuous_const.mul continuous_id
  have he' : Continuous e.symm := continuous_const.mul continuous_id
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ he he'
  have hpos := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map e) μ
  refine ⟨(Measure.addHaarScalarFactor (μ.map e) μ : ENNReal), by exact_mod_cast hpos.ne',
    ENNReal.coe_ne_top, ?_⟩
  exact Measure.isAddLeftInvariant_eq_smul (μ.map e) μ

section GenuineExtension

open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

variable {G : Type*} [Group G] {A : Type*} [CommGroup A] (c : CentralTwoCocycle G A)
  {G' : Type*} [Group G'] (j : G' →* c.Extension) (L : G ≃* G') (ε : A →* ℂˣ)

/-- The genuine extension of a function `F` on `G'` to the extension of `G ≃ G'` split by `j`:
writing `g = inl(a) j(y)`, its value is `ε(a) F(y)`. -/
def kpGenuineExtension (F : G' → ℂ) (g : c.Extension) : ℂ :=
  (ε ((g * (j (L (projection c g)))⁻¹).left) : ℂ) * F (L (projection c g))

variable {c j L}

theorem projection_splitting_symm (hj : ∀ y, L (projection c (j y)) = y) (p : G) :
    projection c (j (L p)) = p :=
  L.injective (hj (L p))

/-- Every element of the extension is `inl(a) j(y)`. -/
theorem eq_inl_mul_splitting (hj : ∀ y, L (projection c (j y)) = y) (g : c.Extension) :
    g = inl c ((g * (j (L (projection c g)))⁻¹).left) * j (L (projection c g)) := by
  have hr : (g * (j (L (projection c g)))⁻¹).right = 1 := by
    change projection c (g * (j (L (projection c g)))⁻¹) = 1
    rw [map_mul, map_inv, projection_splitting_symm hj, mul_inv_cancel]
  have h : inl c ((g * (j (L (projection c g)))⁻¹).left) = g * (j (L (projection c g)))⁻¹ :=
    NormalizedTwoCocycle.Extension.ext rfl hr.symm
  rw [h, inv_mul_cancel_right]

theorem exists_eq_inl_mul_splitting (hj : ∀ y, L (projection c (j y)) = y) (g : c.Extension) :
    ∃ a y, g = inl c a * j y :=
  ⟨_, _, eq_inl_mul_splitting hj g⟩

theorem kpGenuineExtension_inl_mul_splitting (hj : ∀ y, L (projection c (j y)) = y)
    (F : G' → ℂ) (a : A) (y : G') :
    kpGenuineExtension c j L ε F (inl c a * j y) = ε a * F y := by
  have hp : L (projection c (inl c a * j y)) = y := by
    rw [map_mul, NormalizedTwoCocycle.Extension.projection_inl, one_mul, hj]
  unfold kpGenuineExtension
  rw [hp, mul_inv_cancel_right, NormalizedTwoCocycle.Extension.inl_left]

theorem kpGenuineExtension_splitting (hj : ∀ y, L (projection c (j y)) = y) (F : G' → ℂ)
    (y : G') : kpGenuineExtension c j L ε F (j y) = F y := by
  have h := kpGenuineExtension_inl_mul_splitting ε hj F 1 y
  rwa [map_one, one_mul, map_one, Units.val_one, one_mul] at h

theorem kpGenuineExtension_inl_mul (hj : ∀ y, L (projection c (j y)) = y) (F : G' → ℂ)
    (b : A) (g : c.Extension) :
    kpGenuineExtension c j L ε F (inl c b * g) = ε b * kpGenuineExtension c j L ε F g := by
  obtain ⟨a, y, rfl⟩ := exists_eq_inl_mul_splitting hj g
  rw [← mul_assoc, ← map_mul, kpGenuineExtension_inl_mul_splitting ε hj,
    kpGenuineExtension_inl_mul_splitting ε hj, map_mul, Units.val_mul, mul_assoc]

theorem kpGenuineExtension_mul_splitting (hj : ∀ y, L (projection c (j y)) = y)
    (F : G' → ℂ) (g : c.Extension) (x : G') :
    kpGenuineExtension c j L ε F (g * j x) =
      kpGenuineExtension c j L ε (fun y => F (y * x)) g := by
  obtain ⟨a, y, rfl⟩ := exists_eq_inl_mul_splitting hj g
  rw [mul_assoc, ← map_mul, kpGenuineExtension_inl_mul_splitting ε hj,
    kpGenuineExtension_inl_mul_splitting ε hj]

theorem kpGenuineExtension_splitting_mul (hj : ∀ y, L (projection c (j y)) = y)
    (F : G' → ℂ) (x : G') (g : c.Extension) :
    kpGenuineExtension c j L ε F (j x * g) =
      kpGenuineExtension c j L ε (fun y => F (x * y)) g := by
  obtain ⟨a, y, rfl⟩ := exists_eq_inl_mul_splitting hj g
  have hcomm : j x * inl c a = inl c a * j x :=
    (Subgroup.mem_center_iff.mp (c.inl_mem_center a)) (j x)
  rw [← mul_assoc, hcomm, mul_assoc, ← map_mul, kpGenuineExtension_inl_mul_splitting ε hj,
    kpGenuineExtension_inl_mul_splitting ε hj]

theorem kpGenuineExtension_const_mul (k : ℂ) (F : G' → ℂ) (g : c.Extension) :
    kpGenuineExtension c j L ε (fun y => k * F y) g = k * kpGenuineExtension c j L ε F g := by
  unfold kpGenuineExtension
  ring

/-- Left translation of the genuine extension of a function in a principal series of `GL_r(ℂ)`
by a central element times the split image of a diagonal matrix. -/
theorem kpGenuineExtension_inl_mul_splitting_diagonal_mul {r : ℕ}
    {j : Langlands.GeneralLinear r ℂ →* c.Extension} {L : G ≃* Langlands.GeneralLinear r ℂ}
    (hj : ∀ y, L (projection c (j y)) = y) {χ : ℕ → ℂˣ → ℂ} {F : Langlands.GeneralLinear r ℂ → ℂ}
    (hF : F ∈ Langlands.Archimedean.principalSeries ℂ r χ) (ζ : A) (d : Fin r → ℂˣ)
    (g : c.Extension) :
    kpGenuineExtension c j L ε F (inl c ζ * j (GeneralLinear.Iwasawa.diagonalUnits d) * g) =
      ε ζ * Langlands.Archimedean.principalSeriesCharacter ℂ r χ d *
        kpGenuineExtension c j L ε F g := by
  rw [mul_assoc, kpGenuineExtension_inl_mul ε hj, kpGenuineExtension_splitting_mul ε hj]
  have hF' : (fun y => F (GeneralLinear.Iwasawa.diagonalUnits d * y)) =
      fun y => Langlands.Archimedean.principalSeriesCharacter ℂ r χ d * F y := by
    funext y
    simpa using hF.2 d 1 y
  rw [hF', kpGenuineExtension_const_mul, mul_assoc]

end GenuineExtension

/-- Conjugation by `z y` with `z` central is conjugation by `y`. -/
theorem central_mul_conj_eq_conj {E : Type*} [Group E] {z : E} (hz : z ∈ Subgroup.center E)
    (y x : E) :
    z * y * x * (z * y)⁻¹ = y * x * y⁻¹ := by
  have h := Subgroup.mem_center_iff.mp hz (y * x * y⁻¹)
  rw [mul_inv_rev]
  calc z * y * x * (y⁻¹ * z⁻¹) = (z * (y * x * y⁻¹)) * z⁻¹ := by group
    _ = (y * x * y⁻¹) * z * z⁻¹ := by rw [← h]
    _ = y * x * y⁻¹ := by group

/-- An element of a subtype carrying a `Unique` structure is its default element. -/
theorem val_eq_default_val_of_unique {α : Sort*} {P : α → Prop} (U : Unique {s // P s})
    (s : α) (hs : P s) : s = U.default.val :=
  congrArg Subtype.val (U.uniq ⟨s, hs⟩)

section ComplexPlace

open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open GeneralLinear (transvectionUnit blockUnipotent blockUnipotent_val sumBlockUnipotent
  InversionRoot IsInversionRoot inversionCoordinates inversionCoordinates_symm_entry)
open ComplexConjugate

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]

/-- On the upper unipotent subgroup, a splitting at a complex place transported from `GL_r(ℂ)`
is the canonical lift `kpLocalUpperUnipotentLift`: both are homomorphic sections of the
projection over the upper unipotent subgroup, and such a section is unique. -/
theorem kpComplexPlaceSplitting_upperUnipotent [NumberField.IsTotallyComplex K] {r : ℕ}
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension] (hA : ∀ a : A, a ^ n = 1)
    {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)
    (w : NumberField.InfinitePlace K)
    (x : GeneralLinear.upperUnipotent r (placeCompletion K (.inr w))) :
    j w (kpComplexPlaceLinearEquiv (NumberField.IsTotallyComplex.isComplex w) r x.val) =
      kpLocalUpperUnipotentLift D hA (.inr w) x := by
  let L := kpComplexPlaceLinearEquiv (K := K) (NumberField.IsTotallyComplex.isComplex w) r
  let s : GeneralLinear.upperUnipotent r (placeCompletion K (.inr w)) →*
      (D.localCocycle (.inr w)).Extension :=
    (j w).comp (L.toMonoidHom.comp (GeneralLinear.upperUnipotent r _).subtype)
  have hs : ∀ y, projection (D.localCocycle (.inr w)) (s y) = y.val := fun y =>
    L.injective ((hj w).2 (L y.val))
  unfold kpLocalUpperUnipotentLift
  exact DFunLike.congr_fun (val_eq_default_val_of_unique _ s hs) x

/-- The adele supported at an infinite place `w` with component `x` is the infinite adele
inclusion of `x`. -/
theorem kpAdeleSingle_inr_eq_infiniteAdditiveInclusion (w : NumberField.InfinitePlace K)
    (x : placeCompletion K (.inr w)) :
    kpAdeleSingle (.inr w) x = HeckeFunctionalEquation.infiniteAdditiveInclusion K w x := by
  classical
  apply Prod.ext
  · funext w'
    change RestrictedProduct.single (kpNumberFieldIntegralRings (K := K)) (.inr w) x (.inr w') =
      Pi.single (M := fun w : NumberField.InfinitePlace K => InfiniteCompletion K w) w x w'
    by_cases h : w' = w
    · subst w'
      rw [RestrictedProduct.single_eq_same]
      exact (Pi.single_eq_same (M := fun w : NumberField.InfinitePlace K => InfiniteCompletion K w)
        w x).symm
    · rw [RestrictedProduct.single_eq_of_ne _ _ (Sum.inr_injective.ne h)]
      exact (Pi.single_eq_of_ne (M := fun w : NumberField.InfinitePlace K => InfiniteCompletion K w)
        h x).symm
  · apply IsDedekindDomain.FiniteAdeleRing.ext K
    intro v
    change finitePlaceCompletionRingEquiv v
      (RestrictedProduct.single (kpNumberFieldIntegralRings (K := K)) (.inr w) x (.inl v)) = 0
    rw [RestrictedProduct.single_eq_of_ne _ _ (by simp)]
    change (finitePlaceCompletionRingEquiv v)
      (0 : (NumberField.HeightOneSpectrum.adicAbv K v).Completion) = 0
    exact (finitePlaceCompletionRingEquiv v).map_zero

/-- Every upper unipotent `2 × 2` matrix is the block unipotent matrix of its `(0, 1)` entry. -/
theorem upperUnipotent_two_eq_blockUnipotent {F : Type*} [Field F]
    (m : GeneralLinear.upperUnipotent 2 F) :
    m.val = blockUnipotent (rfl : 1 + 1 = 2)
      (Matrix.of fun _ _ => (m.val : Matrix (Fin 2) (Fin 2) F) 0 1) := by
  have h00 : (m.val : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 := m.property.2 0
  have h11 : (m.val : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := m.property.2 1
  have h10 : (m.val : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := m.property.1 (by decide)
  apply Units.ext
  rw [blockUnipotent_val]
  ext i k
  fin_cases i <;> fin_cases k <;> simp [h10] <;> rfl

/-- The lift of the upper root subgroup `x ↦ (1 x; 0 1)` at a place, through the canonical lift
of the upper unipotent subgroup. -/
def kpLocalUpperRootLift (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A)
    (hA : ∀ a : A, a ^ n = 1) (v : NumberFieldPlace K) :
    Multiplicative (placeCompletion K v) →* (D.localCocycle v).Extension :=
  (kpLocalUpperUnipotentLift D hA v).comp
    (upperTransvectionHom (show (0 : Fin 2) < 1 from Fin.zero_lt_one))

open scoped Classical in
/-- The canonical lift of an upper unipotent `2 × 2` matrix lies in the local unipotent subgroup of
the rank-two example. -/
theorem kpLocalUpperUnipotentLift_mem_kpRankTwoWhittakerLocalUnipotent
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    {σ : RationalGL K 2 →* D.cocycle.Extension}
    (U : letI := D.adelicTopology
      UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
    (hA : ∀ a : A, a ^ n = 1) (v : NumberFieldPlace K)
    (m : GeneralLinear.upperUnipotent 2 (placeCompletion K v)) :
    kpLocalUpperUnipotentLift D hA v m ∈ kpRankTwoWhittakerLocalUnipotent D U v := by
  let _ := D.adelicTopology
  have hm : m = ⟨blockUnipotent (rfl : 1 + 1 = 2)
      (Matrix.of fun _ _ => (m.val : Matrix (Fin 2) (Fin 2) (placeCompletion K v)) 0 1),
      Langlands.Covering.GenuineAutomorphic.blockUnipotent_mem_upperUnipotent _ _⟩ :=
    Subtype.ext (upperUnipotent_two_eq_blockUnipotent m)
  rw [hm]
  have h := localEmbedding_kpLocalUpperUnipotentLift_blockUnipotent D hA v (rfl : 1 + 1 = 2)
    (U.isUnipotentLift rfl)
    (Matrix.of fun _ _ => (m.val : Matrix (Fin 2) (Fin 2) (placeCompletion K v)) 0 1)
  rw [kpRankTwoWhittakerLocalUnipotent, Subgroup.mem_comap, MonoidHom.mem_range]
  refine ⟨Multiplicative.ofAdd ((Matrix.of fun _ _ =>
    (m.val : Matrix (Fin 2) (Fin 2) (placeCompletion K v)) 0 1).map (kpAdeleSingle v)), ?_⟩
  convert h.symm using 3

/-- The lifted upper root parametrization has values in the local unipotent subgroup and the
`(0, 1)` entry of its projection is the parameter. -/
theorem kpLocalUpperRootLift_spec
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    {σ : RationalGL K 2 →* D.cocycle.Extension}
    (U : letI := D.adelicTopology
      UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
    (hA : ∀ a : A, a ^ n = 1) (v : NumberFieldPlace K) (x : Multiplicative (placeCompletion K v)) :
    kpLocalUpperRootLift D hA v x ∈ kpRankTwoWhittakerLocalUnipotent D U v ∧
      ((projection (D.localCocycle v) (kpLocalUpperRootLift D hA v x) :
        RationalGL (placeCompletion K v) 2) : Matrix (Fin 2) (Fin 2) (placeCompletion K v)) 0 1 =
        Multiplicative.toAdd x := by
  refine ⟨kpLocalUpperUnipotentLift_mem_kpRankTwoWhittakerLocalUnipotent D U hA v _, ?_⟩
  change ((projection (D.localCocycle v) (kpLocalUpperUnipotentLift D hA v _) :
    RationalGL (placeCompletion K v) 2) : Matrix (Fin 2) (Fin 2) (placeCompletion K v)) 0 1 = _
  rw [projection_kpLocalUpperUnipotentLift]
  change Matrix.transvection 0 1 (Multiplicative.toAdd x) 0 1 = Multiplicative.toAdd x
  simp only [Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.single_apply_same, zero_add]

/-- At a complex place the lifted upper root parametrization is the transported splitting of the
upper root subgroup of `GL₂(ℂ)`. -/
theorem kpLocalUpperRootLift_inr [NumberField.IsTotallyComplex K]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension] (hA : ∀ a : A, a ^ n = 1)
    {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)
    (w : NumberField.InfinitePlace K) (x : placeCompletion K (.inr w)) :
    kpLocalUpperRootLift D hA (.inr w) (Multiplicative.ofAdd x) =
      j w (transvectionUnit 0 1 (by decide)
        (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (NumberField.IsTotallyComplex.isComplex w) x)) := by
  unfold kpLocalUpperRootLift
  rw [MonoidHom.comp_apply, ← kpComplexPlaceSplitting_upperUnipotent D hA hj w]
  congr 1
  apply Units.ext
  change RingEquiv.mapMatrix (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (NumberField.IsTotallyComplex.isComplex w)) (Matrix.transvection 0 1 x) =
    Matrix.transvection 0 1 (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (NumberField.IsTotallyComplex.isComplex w) x)
  ext i k
  fin_cases i <;> fin_cases k <;> simp [Matrix.transvection, Matrix.single, Matrix.of_apply]
  exact congrArg (NumberField.InfinitePlace.Completion.extensionEmbedding w) (zero_add x)

/-- The positive root `(0, 1)` is the only root of `GL₂` made negative by the reversal
permutation. -/
theorem inversionRoot_revPerm_two_val (p : InversionRoot (Fin.revPerm : Equiv.Perm (Fin 2))) :
    p.val = (0, 1) := by
  obtain ⟨⟨i, k⟩, hik⟩ := p
  revert hik
  fin_cases i <;> fin_cases k <;> decide

/-- The roots of `GL₂` made negative by the reversal form a one-point type. -/
@[instance_reducible]
def inversionRootRevPermTwoUnique : Unique (InversionRoot (Fin.revPerm : Equiv.Perm (Fin 2))) where
  default := ⟨(0, 1), by decide⟩
  uniq p := Subtype.ext (inversionRoot_revPerm_two_val p)

attribute [local instance] inversionRootRevPermTwoUnique

/-- In rank two the inversion coordinates of the reversal are the upper root coordinate. -/
theorem inversionCoordinates_symm_revPerm_two
    (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin 2)) → ℂ)
    (p : InversionRoot (Fin.revPerm : Equiv.Perm (Fin 2))) :
    ((inversionCoordinates (F := ℂ) Fin.revPerm).symm x).val =
      transvectionUnit 0 1 (show (0 : Fin 2) ≠ 1 by decide) (x p) := by
  have hp : p = ⟨(0, 1), by decide⟩ := Subsingleton.elim _ _
  subst hp
  have h01 : IsInversionRoot (Fin.revPerm : Equiv.Perm (Fin 2)) (0, 1) := by decide
  have h00 : ¬ IsInversionRoot (Fin.revPerm : Equiv.Perm (Fin 2)) (0, 0) := by decide
  have h10 : ¬ IsInversionRoot (Fin.revPerm : Equiv.Perm (Fin 2)) (1, 0) := by decide
  have h11 : ¬ IsInversionRoot (Fin.revPerm : Equiv.Perm (Fin 2)) (1, 1) := by decide
  apply Units.ext
  ext i k
  rw [inversionCoordinates_symm_entry]
  fin_cases i <;> fin_cases k <;>
    simp [h01, h00, h10, h11, transvectionUnit, Matrix.transvection, Matrix.single, Matrix.of_apply]

/-- The reversal permutation matrix of `GL₂` is an involution. -/
theorem permutation_revPerm_two_inv :
    (GeneralLinear.permutation 2 ℂ Fin.revPerm)⁻¹ = GeneralLinear.permutation 2 ℂ Fin.revPerm := by
  rw [← map_inv]
  congr 1

/-- The coordinate Jacquet integrand in rank two, in the single coordinate of the upper root. -/
theorem kpComplexCoordinateJacquetIntegrand_two (F : Langlands.GeneralLinear 2 ℂ → ℂ)
    (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin 2)) → ℂ)
    (p : InversionRoot (Fin.revPerm : Equiv.Perm (Fin 2))) :
    kpComplexCoordinateJacquetIntegrand F x =
      conj ((Langlands.LocalFactor.Archimedean.complexStandardCharacter (x p) : Circle) : ℂ) *
        F (GeneralLinear.permutation 2 ℂ Fin.revPerm *
          transvectionUnit 0 1 (show (0 : Fin 2) ≠ 1 by decide) (x p)) := by
  unfold kpComplexCoordinateJacquetIntegrand
  rw [Finset.sum_eq_single p (fun b _ hb => absurd (Subsingleton.elim b p) hb)
    (fun h => absurd (Finset.mem_univ p) h), inversionCoordinates_symm_revPerm_two x p,
    permutation_revPerm_two_inv]
  have hp := inversionRoot_revPerm_two_val p
  have hcond : ((p.1.2 : ℕ) = p.1.1 + 1) := by rw [hp]; rfl
  simp only [hcond, ↓reduceIte]

/-- The measure `|dz ∧ dz̄|` transported to the completion at a complex place. -/
def kpComplexPlaceMeasure [NumberField.IsTotallyComplex K] (w : NumberField.InfinitePlace K) :
    @Measure (placeCompletion K (.inr w)) (borel _) :=
  @Measure.map ℂ (placeCompletion K (.inr w)) _ (borel _)
    (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (NumberField.IsTotallyComplex.isComplex w)).symm
    Langlands.LocalFactor.Archimedean.complexStandardMeasure.measure

/-- The transported measure is an additive Haar measure. -/
theorem kpComplexPlaceMeasure_isAddHaarMeasure [NumberField.IsTotallyComplex K]
    (w : NumberField.InfinitePlace K) :
    letI : MeasurableSpace (placeCompletion K (.inr w)) := borel _
    (kpComplexPlaceMeasure w).IsAddHaarMeasure := by
  let _ : MeasurableSpace (placeCompletion K (.inr w)) := borel _
  have _ : BorelSpace (placeCompletion K (.inr w)) := ⟨rfl⟩
  let h : ℂ ≃ₜ placeCompletion K (.inr w) :=
    (NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (NumberField.IsTotallyComplex.isComplex w)).symm.toHomeomorph
  let a : ℂ ≃+ placeCompletion K (.inr w) :=
    (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (NumberField.IsTotallyComplex.isComplex w)).symm.toAddEquiv
  exact a.isAddHaarMeasure_map _ h.continuous h.symm.continuous

/-- **The archimedean local Jacquet integral in coordinates.** At a complex place, with the
lifted upper root parametrization, the transported measure `|dz ∧ dz̄|`, the lift through the
splitting of the reversal permutation matrix, and a character corresponding to the standard
character of `ℂ`, the local Jacquet integral at `1` of the genuine extension of a function `F` on
`GL₂(ℂ)` is the coordinate Jacquet integral of `F`. -/
theorem kpRankTwoWhittakerLocalJacquetIntegral_inr_eq_coordinate [NumberField.IsTotallyComplex K]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension] (hA : ∀ a : A, a ^ n = 1)
    {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)
    (w : NumberField.InfinitePlace K) (ε : A →* ℂˣ) (F : Langlands.GeneralLinear 2 ℂ → ℂ)
    (ψ : AddChar (placeCompletion K (.inr w)) Circle)
    (hψ : ∀ x, ψ x = Langlands.LocalFactor.Archimedean.complexStandardCharacter
      (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (NumberField.IsTotallyComplex.isComplex w) x)) :
    letI : MeasurableSpace (placeCompletion K (.inr w)) := borel _
    kpRankTwoWhittakerLocalJacquetIntegral (kpLocalUpperRootLift D hA (.inr w)) ψ
        (kpComplexPlaceMeasure w)
        (kpGenuineExtension (D.localCocycle (.inr w)) (j w)
          (kpComplexPlaceLinearEquiv (NumberField.IsTotallyComplex.isComplex w) 2) ε F)
        1 (j w (GeneralLinear.permutation 2 ℂ Fin.revPerm)) 1 =
      kpComplexCoordinateJacquetIntegral F := by
  let _ : MeasurableSpace (placeCompletion K (.inr w)) := borel _
  have _ : BorelSpace (placeCompletion K (.inr w)) := ⟨rfl⟩
  let e : ℂ ≃ᵐ placeCompletion K (.inr w) :=
    @Homeomorph.toMeasurableEquiv ℂ (placeCompletion K (.inr w)) _ _ _ _ _ _
      ((NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        (NumberField.IsTotallyComplex.isComplex w)).symm.toHomeomorph :
          ℂ ≃ₜ placeCompletion K (.inr w))
  have hmap (g : placeCompletion K (.inr w) → ℂ) :
      ∫ y, g y ∂kpComplexPlaceMeasure w =
        ∫ z, g (e z) ∂Langlands.LocalFactor.Archimedean.complexStandardMeasure.measure :=
    integral_map_equiv e g
  have heφ (z : ℂ) : NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (NumberField.IsTotallyComplex.isComplex w) (e z) = z :=
    (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (NumberField.IsTotallyComplex.isComplex w)).apply_symm_apply z
  have hneg (z : ℂ) : ((ψ (-(e z)) : Circle) : ℂ) =
      conj ((Langlands.LocalFactor.Archimedean.complexStandardCharacter z : Circle) : ℂ) := by
    rw [hψ]
    have h : NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (NumberField.IsTotallyComplex.isComplex w) (-(e z)) = -z :=
      (map_neg _ (e z)).trans (congrArg Neg.neg (heφ z))
    rw [h, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  unfold kpRankTwoWhittakerLocalJacquetIntegral kpComplexCoordinateJacquetIntegral
    kpComplexCoordinateMeasure
  rw [hmap, ← (measurePreserving_funUnique
    Langlands.LocalFactor.Archimedean.complexStandardMeasure.measure
    (InversionRoot (Fin.revPerm : Equiv.Perm (Fin 2)))).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change ((ψ (-(e (x default))) : Circle) : ℂ) *
      kpGenuineExtension (D.localCocycle (.inr w)) (j w)
        (kpComplexPlaceLinearEquiv (NumberField.IsTotallyComplex.isComplex w) 2) ε F
        (1 * j w (GeneralLinear.permutation 2 ℂ Fin.revPerm) *
          kpLocalUpperRootLift D hA (.inr w) (Multiplicative.ofAdd (e (x default))) * 1) =
    kpComplexCoordinateJacquetIntegrand F x
  rw [kpComplexCoordinateJacquetIntegrand_two F x default, kpLocalUpperRootLift_inr D hA hj w,
    heφ, one_mul, mul_one, ← map_mul, kpGenuineExtension_splitting ε (fun y => (hj w).2 y) F,
    hneg]

/-- Multiplication by a nonzero element rescales the transported measure at a complex place by a
finite nonzero factor. -/
theorem exists_kpComplexPlaceMeasure_map_mulLeft [NumberField.IsTotallyComplex K]
    (w : NumberField.InfinitePlace K) {b : placeCompletion K (.inr w)} (hb : b ≠ 0) :
    letI : MeasurableSpace (placeCompletion K (.inr w)) := borel _
    ∃ cμ : ENNReal, cμ ≠ 0 ∧ cμ ≠ ⊤ ∧
      (kpComplexPlaceMeasure w).map (b * ·) = cμ • kpComplexPlaceMeasure w := by
  let _ : MeasurableSpace (placeCompletion K (.inr w)) := borel _
  have _ : BorelSpace (placeCompletion K (.inr w)) := ⟨rfl⟩
  let φ := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (NumberField.IsTotallyComplex.isComplex w)
  let h : ℂ ≃ₜ placeCompletion K (.inr w) :=
    (NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (NumberField.IsTotallyComplex.isComplex w)).symm.toHomeomorph
  have hφb : φ b ≠ 0 := (map_ne_zero φ).mpr hb
  obtain ⟨cμ, h0, htop, hμ⟩ := exists_map_mulLeft_eq_smul
    Langlands.LocalFactor.Archimedean.complexStandardMeasure.measure hφb
  refine ⟨cμ, h0, htop, ?_⟩
  have hh : Measurable h := h.continuous.measurable
  have hmul : Measurable fun x : placeCompletion K (.inr w) => b * x :=
    (continuous_const.mul continuous_id).measurable
  have hmul' : Measurable fun z : ℂ => φ b * z := (continuous_const.mul continuous_id).measurable
  have hcomp : (fun x : placeCompletion K (.inr w) => b * x) ∘ h = h ∘ fun z => φ b * z := by
    funext z
    exact (congrArg (fun t => t * φ.symm z) (φ.symm_apply_apply b)).symm.trans
      (map_mul φ.symm (φ b) z).symm
  change Measure.map (fun x => b * x) (Measure.map h _) = cμ • Measure.map h _
  rw [Measure.map_map hmul hh, hcomp, ← Measure.map_map hh hmul', hμ, Measure.map_smul]
  exact hh.aemeasurable

/-- **The archimedean factor of the product expansion.** At a complex place, for a function `F`
in a principal series of `GL₂(ℂ)` and its genuine extension through the splitting `j w`, the
local Jacquet integral for the character `x ↦ ψ(b x)`, at the left translate
`ζ₁ j_w(diag(d))` and the right translate by `(ζ₂ j_w(diag(β, 1)))⁻¹` with `β` the image of `b`
in `ℂ`, is the coordinate Jacquet integral of `F` times the characters of the two torus
elements and the factor `cμ` by which multiplication by `b` rescales the measure. -/
theorem kpRankTwoWhittakerLocalJacquetIntegral_inr_eq_mul_coordinate
    [NumberField.IsTotallyComplex K]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension] (hA : ∀ a : A, a ^ n = 1)
    {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)
    (w : NumberField.InfinitePlace K) (ε : A →* ℂˣ) {χ : ℕ → ℂˣ → ℂ}
    {F : Langlands.GeneralLinear 2 ℂ → ℂ} (hF : F ∈ Langlands.Archimedean.principalSeries ℂ 2 χ)
    (ψ : AddChar (placeCompletion K (.inr w)) Circle)
    (hψ : ∀ x, ψ x = Langlands.LocalFactor.Archimedean.complexStandardCharacter
      (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (NumberField.IsTotallyComplex.isComplex w) x))
    {b : placeCompletion K (.inr w)} (hb : b ≠ 0) (β : ℂˣ)
    (hβ : (β : ℂ) = NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (NumberField.IsTotallyComplex.isComplex w) b)
    (cμ : ENNReal)
    (hμ : letI : MeasurableSpace (placeCompletion K (.inr w)) := borel _
      (kpComplexPlaceMeasure w).map (b * ·) = cμ • kpComplexPlaceMeasure w)
    (ζ₁ ζ₂ : A) (d : Fin 2 → ℂˣ) :
    letI : MeasurableSpace (placeCompletion K (.inr w)) := borel _
    kpRankTwoWhittakerLocalJacquetIntegral (kpLocalUpperRootLift D hA (.inr w))
        (ψ.compAddMonoidHom (AddMonoidHom.mulLeft b)) (kpComplexPlaceMeasure w)
        (kpGenuineExtension (D.localCocycle (.inr w)) (j w)
          (kpComplexPlaceLinearEquiv (NumberField.IsTotallyComplex.isComplex w) 2) ε F)
        (NormalizedTwoCocycle.Extension.inl _ ζ₁ * j w (GeneralLinear.Iwasawa.diagonalUnits d))
        (j w (GeneralLinear.permutation 2 ℂ Fin.revPerm))
        (NormalizedTwoCocycle.Extension.inl _ ζ₂ *
          j w (GeneralLinear.Iwasawa.diagonalUnits ![β, 1]))⁻¹ =
      ε ζ₁ * Langlands.Archimedean.principalSeriesCharacter ℂ 2 χ d *
        (ε ζ₂⁻¹ * Langlands.Archimedean.principalSeriesCharacter ℂ 2 χ ![1, β⁻¹]) *
        cμ.toReal * kpComplexCoordinateJacquetIntegral F := by
  let _ : MeasurableSpace (placeCompletion K (.inr w)) := borel _
  have hjw : ∀ y, kpComplexPlaceLinearEquiv (NumberField.IsTotallyComplex.isComplex w) 2
      (projection (D.localCocycle (.inr w)) (j w y)) = y := fun y => (hj w).2 y
  have hcent (ζ : A) : NormalizedTwoCocycle.Extension.inl (D.localCocycle (.inr w)) ζ ∈
      Subgroup.center (D.localCocycle (.inr w)).Extension :=
    (D.localCocycle (.inr w)).inl_mem_center ζ
  set m := NormalizedTwoCocycle.Extension.inl (D.localCocycle (.inr w)) ζ₂ *
    j w (GeneralLinear.Iwasawa.diagonalUnits ![β, 1]) with hm
  set P := GeneralLinear.permutation 2 ℂ Fin.revPerm with hP
  have hconj (x : placeCompletion K (.inr w)) :
      m * kpLocalUpperRootLift D hA (.inr w) (Multiplicative.ofAdd x) * m⁻¹ =
        kpLocalUpperRootLift D hA (.inr w) (Multiplicative.ofAdd (b * x)) := by
    rw [hm, central_mul_conj_eq_conj (hcent ζ₂), kpLocalUpperRootLift_inr D hA hj w,
      kpLocalUpperRootLift_inr D hA hj w, ← map_inv, ← map_mul, ← map_mul,
      diagonalUnits_mul_transvectionUnit_mul_inv]
    congr 2
    refine Eq.trans ?_ (map_mul (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (NumberField.IsTotallyComplex.isComplex w)) b x).symm
    simp [hβ]
    rfl
  have hPD : P * (GeneralLinear.Iwasawa.diagonalUnits ![β, 1])⁻¹ * P⁻¹ =
      GeneralLinear.Iwasawa.diagonalUnits ![1, β⁻¹] := by
    have hinv : (GeneralLinear.Iwasawa.diagonalUnits ![β, 1])⁻¹ =
        GeneralLinear.Iwasawa.diagonalUnits ![β⁻¹, 1] := by
      rw [← map_inv]
      congr 1
      funext i
      fin_cases i <;> simp
    rw [hP, permutation_revPerm_two_inv, hinv]
    apply Units.ext
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        GeneralLinear.permutation_entry, GeneralLinear.Iwasawa.diagonalUnits_val,
        Matrix.diagonal_apply] <;> simp
  have hf (g : (D.localCocycle (.inr w)).Extension) :
      kpGenuineExtension (D.localCocycle (.inr w)) (j w)
          (kpComplexPlaceLinearEquiv (NumberField.IsTotallyComplex.isComplex w) 2) ε F
          (j w P * m⁻¹ * (j w P)⁻¹ * g) =
        (ε ζ₂⁻¹ * Langlands.Archimedean.principalSeriesCharacter ℂ 2 χ ![1, β⁻¹]) *
          kpGenuineExtension (D.localCocycle (.inr w)) (j w)
            (kpComplexPlaceLinearEquiv (NumberField.IsTotallyComplex.isComplex w) 2) ε F g := by
    have hW : j w P * m⁻¹ * (j w P)⁻¹ =
        NormalizedTwoCocycle.Extension.inl (D.localCocycle (.inr w)) ζ₂⁻¹ *
          j w (GeneralLinear.Iwasawa.diagonalUnits ![1, β⁻¹]) := by
      have hz : (NormalizedTwoCocycle.Extension.inl (D.localCocycle (.inr w)) ζ₂)⁻¹ =
          NormalizedTwoCocycle.Extension.inl (D.localCocycle (.inr w)) ζ₂⁻¹ :=
        (map_inv _ ζ₂).symm
      rw [← hPD, hm, mul_inv_rev, hz, map_mul (j w), map_mul (j w), map_inv (j w),
        map_inv (j w)]
      have hc := Subgroup.mem_center_iff.mp (hcent ζ₂⁻¹)
        (j w P * (j w (GeneralLinear.Iwasawa.diagonalUnits ![β, 1]))⁻¹)
      rw [← mul_assoc (j w P), hc]
      simp only [mul_assoc]
    rw [hW, kpGenuineExtension_inl_mul_splitting_diagonal_mul ε hjw hF]
  have hη (g : (D.localCocycle (.inr w)).Extension) :
      kpGenuineExtension (D.localCocycle (.inr w)) (j w)
          (kpComplexPlaceLinearEquiv (NumberField.IsTotallyComplex.isComplex w) 2) ε F
          (NormalizedTwoCocycle.Extension.inl _ ζ₁ * j w (GeneralLinear.Iwasawa.diagonalUnits d) *
            g) =
        (ε ζ₁ * Langlands.Archimedean.principalSeriesCharacter ℂ 2 χ d) *
          kpGenuineExtension (D.localCocycle (.inr w)) (j w)
            (kpComplexPlaceLinearEquiv (NumberField.IsTotallyComplex.isComplex w) 2) ε F g :=
    kpGenuineExtension_inl_mul_splitting_diagonal_mul ε hjw hF ζ₁ d g
  have _ : BorelSpace (placeCompletion K (.inr w)) := ⟨rfl⟩
  have _ : MeasurableMul (placeCompletion K (.inr w)) :=
    ⟨fun _ => (continuous_const.mul continuous_id).measurable,
      fun _ => (continuous_id.mul continuous_const).measurable⟩
  have hmain := kpRankTwoWhittakerLocalJacquetIntegral_left_mul_scale
    (kpLocalUpperRootLift D hA (.inr w)) ψ (kpComplexPlaceMeasure w) _ _ _ m 1 hb hconj _ hη _ hf
    cμ hμ
  have hcoord := kpRankTwoWhittakerLocalJacquetIntegral_inr_eq_coordinate D hA hj w ε F ψ hψ
  rw [mul_one, hP] at hmain
  rw [hmain, hcoord]

end ComplexPlace

end Langlands.KazhdanPatterson
