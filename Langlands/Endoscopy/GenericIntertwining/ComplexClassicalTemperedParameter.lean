import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalTemperedStatements
import Langlands.Representation.RealReductive.InductionCartanUnitarity

/-! # The bounded Langlands parameter of a tempered representation of a complex classical group

For an irreducible unitary tempered representation `π` of `Sp_{2n}(ℂ)`, `SO_{2n+1}(ℂ)` or split
`SO_{2m+2}(ℂ)`, a Langlands parameter is a homomorphism `φ : ℂˣ → Ĝ` conjugate to the diagonal
parameter `z ↦ diag(χ₁(z), …, χₙ(z), [1], χₙ(z)⁻¹, …, χ₁(z)⁻¹)` of a unitary character `χ` with
`π ≅ I(χ)`. Given the tempered presentation such a parameter exists, it is continuous and
bounded, and by disjointness it is unique up to conjugacy in the dual group. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SelfDualBlocks ClassicalForm Langlands.Weil.Archimedean Langlands.RealReductive
  MeasureTheory
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix

universe v w w₁ w₂ w₃

/-! ### Unitary equivalence -/

section UnitaryEquivalence

variable {G : Type v} [Group G] [TopologicalSpace G]

theorem IsUnitaryEquivalent.refl (π : HilbertRepresentation.{v, w₁} G) :
    IsUnitaryEquivalent π π :=
  ⟨LinearIsometryEquiv.refl ℂ π.Space, fun _ _ => rfl⟩

theorem IsUnitaryEquivalent.symm {π : HilbertRepresentation.{v, w₁} G}
    {π' : HilbertRepresentation.{v, w₂} G} (h : IsUnitaryEquivalent π π') :
    IsUnitaryEquivalent π' π := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun g x => e.injective ?_⟩
  rw [LinearIsometryEquiv.apply_symm_apply, he, LinearIsometryEquiv.apply_symm_apply]

theorem IsUnitaryEquivalent.trans {π₁ : HilbertRepresentation.{v, w₁} G}
    {π₂ : HilbertRepresentation.{v, w₂} G} {π₃ : HilbertRepresentation.{v, w₃} G}
    (h : IsUnitaryEquivalent π₁ π₂) (h' : IsUnitaryEquivalent π₂ π₃) :
    IsUnitaryEquivalent π₁ π₃ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun g x => by
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, he, he']⟩

theorem IsUnitaryEquivalent.isEquivalent {π : HilbertRepresentation.{v, w₁} G}
    {π' : HilbertRepresentation.{v, w₂} G} (h : IsUnitaryEquivalent π π') : π.IsEquivalent π' := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.toContinuousLinearEquiv, he⟩

end UnitaryEquivalence

/-! ### Conjugacy of parameters -/

section Conjugacy

variable {N : ℕ} {K H : Subgroup (GeneralLinear N ℂ)}

theorem ConjugateIn.refl (φ : ComplexWeil →* H) : ConjugateIn K φ φ :=
  ⟨1, K.one_mem, fun z => by rw [one_mul, inv_one, mul_one]⟩

theorem ConjugateIn.symm {φ φ' : ComplexWeil →* H} (h : ConjugateIn K φ φ') :
    ConjugateIn K φ' φ := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨g⁻¹, K.inv_mem hg, fun z => ?_⟩
  rw [h z]
  group

theorem ConjugateIn.trans {φ φ' φ'' : ComplexWeil →* H} (h : ConjugateIn K φ φ')
    (h' : ConjugateIn K φ' φ'') : ConjugateIn K φ φ'' := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨g', hg', h'⟩ := h'
  refine ⟨g' * g, K.mul_mem hg' hg, fun z => ?_⟩
  rw [h' z, h z]
  group

theorem ConjugateIn.mono {K' : Subgroup (GeneralLinear N ℂ)} (hK : K ≤ K')
    {φ φ' : ComplexWeil →* H} (h : ConjugateIn K φ φ') : ConjugateIn K' φ φ' := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, hK hg, h⟩

/-- Conjugation preserves continuity. -/
theorem ConjugateIn.continuous {φ φ' : ComplexWeil →* H} (h : ConjugateIn K φ φ')
    (hφ : Continuous φ) : Continuous φ' := by
  obtain ⟨g, -, hg⟩ := h
  have h₁ : Continuous fun z => (φ z : GeneralLinear N ℂ) := continuous_subtype_val.comp hφ
  have h₂ : (fun z => (φ' z : GeneralLinear N ℂ)) = fun z => g * (φ z : GeneralLinear N ℂ) * g⁻¹ :=
    funext hg
  have h₃ : Continuous fun z => (φ' z : GeneralLinear N ℂ) := by
    rw [h₂]
    exact (continuous_const.mul h₁).mul continuous_const
  exact continuous_induced_rng.mpr h₃

theorem norm_mul_mul_apply_le (B A B' : Matrix (Fin N) (Fin N) ℂ) (C : ℝ)
    (hA : ∀ k l, ‖A k l‖ ≤ C) (i j : Fin N) :
    ‖(B * A * B') i j‖ ≤ ∑ l, ∑ k, ‖B i k‖ * C * ‖B' l j‖ := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  have h₁ : ‖(B * A) i l‖ ≤ ∑ k, ‖B i k‖ * C := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hA k l) (norm_nonneg _)
  rw [norm_mul, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)

/-- Conjugation preserves boundedness. -/
theorem ConjugateIn.isBoundedParameter {φ φ' : ComplexWeil →* H} (h : ConjugateIn K φ φ')
    (hφ : IsBoundedParameter φ) : IsBoundedParameter φ' := by
  obtain ⟨g, -, hg⟩ := h
  obtain ⟨C, hC⟩ := hφ
  let B : Matrix (Fin N) (Fin N) ℂ := (g : Matrix (Fin N) (Fin N) ℂ)
  let B' : Matrix (Fin N) (Fin N) ℂ := ((g⁻¹ : GeneralLinear N ℂ) : Matrix (Fin N) (Fin N) ℂ)
  let D : Fin N → Fin N → ℝ := fun i j => ∑ l, ∑ k, ‖B i k‖ * max C 0 * ‖B' l j‖
  have hD : ∀ i j, 0 ≤ D i j := fun i j => Finset.sum_nonneg fun l _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (norm_nonneg _) (le_max_right _ _))
      (norm_nonneg _)
  refine ⟨∑ i, ∑ j, D i j, fun z i j => ?_⟩
  have hz : ((φ' z : GeneralLinear N ℂ) : Matrix (Fin N) (Fin N) ℂ) =
      B * ((φ z : GeneralLinear N ℂ) : Matrix (Fin N) (Fin N) ℂ) * B' := by
    rw [hg z, Units.val_mul, Units.val_mul]
  rw [hz]
  refine (norm_mul_mul_apply_le B _ B' (max C 0)
    (fun k l => (hC z k l).trans (le_max_left _ _)) i j).trans ?_
  refine (Finset.single_le_sum (f := fun j => D i j) (fun j _ => hD i j)
    (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, D i j)
    (fun i _ => Finset.sum_nonneg fun j _ => hD i j) (Finset.mem_univ i)

end Conjugacy

/-! ### The normalization over `ℂ` -/

/-- In terms of the normalized absolute value `|z|_ℂ = z z̄` of `ℂ`, character data
`(k, s)` give the character `z ↦ (z/‖z‖)^k |z|_ℂ^s`. -/
theorem character_eq_complexNorm (d : ComplexCharacterData) (z : ComplexWeil) :
    (d.character z : ℂ) = ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ d.weight *
      (((complexNorm z : ℝˣ) : ℝ) : ℂ) ^ d.exponent := by
  rw [d.character_eq, complexNorm_apply, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), ← Complex.cpow_add _ _
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)), two_mul]

/-- A unitary character has purely imaginary exponent. -/
theorem exponent_re_eq_zero {d : ComplexCharacterData}
    (h : ∀ z, ‖(d.character z : ℂ)‖ = 1) : d.exponent.re = 0 := by
  have h₂ := h (Units.mk0 (2 : ℂ) two_ne_zero)
  rw [d.character_eq, Units.val_mk0] at h₂
  have hn : ‖(2 : ℂ)‖ = 2 := by norm_num
  have h₁ : ((2 : ℂ) / ((2 : ℝ) : ℂ)) = 1 := by norm_num
  rw [hn, h₁, one_zpow, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos two_pos] at h₂
  have hl := congrArg Real.log h₂
  rw [Real.log_rpow two_pos, Real.log_one] at hl
  have hre : (2 * d.exponent).re = 0 :=
    (mul_eq_zero.mp hl).resolve_right (Real.log_pos one_lt_two).ne'
  simpa using hre

/-! ### Unitarity of the unitary principal series -/

theorem isUnitary_ofCharacter_of_norm_eq_one {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ : G →* ℂˣ) (hχ : Continuous χ) (h : ∀ g, ‖(χ g : ℂ)‖ = 1) :
    (HilbertRepresentation.ofCharacter χ hχ).IsUnitary := by
  intro g x y
  let L : ℂ →ₗᵢ[ℂ] ℂ :=
    { toLinearMap := (χ g : ℂ) • LinearMap.id
      norm_map' := fun a => by
        change ‖(χ g : ℂ) • a‖ = ‖a‖
        rw [norm_smul, h g, one_mul] }
  exact L.inner_map_map x y

theorem norm_torusProduct {n N : ℕ} {χ : TorusCharacter n} (hχ : IsUnitary χ)
    (r : Fin n → Fin N) (t : Fin N → ℂˣ) : ‖((torusProduct χ r t : ℂˣ) : ℂ)‖ = 1 := by
  change ‖((∏ i, χ i (t (r i)) : ℂˣ) : ℂ)‖ = 1
  rw [Units.coe_prod, norm_prod]
  exact Finset.prod_eq_one fun i _ => hχ i _

section BC

variable (b : Family) {n : ℕ}

/-- The diagonal entries of an element of the split part of the Borel pair are real. -/
theorem bcBorel_splitPart_im (X : (bcBorel b n).pair.splitPart) (x : Index b n) :
    ((X : Mat b n ℂ) x x).im = 0 := by
  have hs := (bcBorel b n).pair.dagger_eq _ X.2
  change (X : Mat b n ℂ)ᴴ = X at hs
  have hx := congrArg (fun A : Mat b n ℂ => A x x) hs
  simp only [Matrix.conjTranspose_apply] at hx
  exact Complex.conj_eq_iff_im.mp hx

/-- For unitary `χ` the exponent `ν_χ` is imaginary on the split part. -/
theorem bcExponent_re (d : Fin n → ComplexCharacterData) (hd : IsUnitary (dataCharacter d))
    (X : (bcBorel b n).pair.splitPart) : (bcExponent b d X).re = 0 := by
  change (∑ i, 2 * (d i).exponent * (X : Mat b n ℂ) (row b i) (row b i)).re = 0
  rw [Complex.re_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [Complex.mul_re, exponent_re_eq_zero (hd i), bcBorel_splitPart_im b X]

/-- **Unitarity**: for unitary `χ` the principal series `I(χ)` is unitary. -/
theorem isUnitary_bcPrincipalSeries (d : Fin n → ComplexCharacterData)
    (hd : IsUnitary (dataCharacter d)) : (bcPrincipalSeries b d).IsUnitary :=
  ParabolicPair.isUnitary_normalizedInduction_of_cartan _ _ _
    (isUnitary_ofCharacter_of_norm_eq_one _ _ fun _ => norm_torusProduct hd _ _)
    (bcExponent_re b d hd)

end BC

section Even

variable (m : ℕ)

/-- The diagonal entries of an element of the split part of the Borel pair are real. -/
theorem evenBorel_splitPart_im (X : (evenBorel m).pair.splitPart) (x : Index .sp (m + 1)) :
    ((X : Mat .sp (m + 1) ℂ) x x).im = 0 := by
  have hs := (evenBorel m).pair.dagger_eq _ X.2
  change (X : Mat .sp (m + 1) ℂ)ᴴ = X at hs
  have hx := congrArg (fun A : Mat .sp (m + 1) ℂ => A x x) hs
  simp only [Matrix.conjTranspose_apply] at hx
  exact Complex.conj_eq_iff_im.mp hx

theorem evenExponent_re (d : Fin (m + 1) → ComplexCharacterData)
    (hd : IsUnitary (dataCharacter d)) (X : (evenBorel m).pair.splitPart) :
    (evenExponent m d X).re = 0 := by
  change (∑ i, 2 * (d i).exponent * (X : Mat .sp (m + 1) ℂ) (row .sp i) (row .sp i)).re = 0
  rw [Complex.re_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [Complex.mul_re, exponent_re_eq_zero (hd i), evenBorel_splitPart_im m X]

/-- **Unitarity** for split `SO_{2m+2}(ℂ)`. -/
theorem isUnitary_evenPrincipalSeries (d : Fin (m + 1) → ComplexCharacterData)
    (hd : IsUnitary (dataCharacter d)) : (evenPrincipalSeries m d).IsUnitary :=
  ParabolicPair.isUnitary_normalizedInduction_of_cartan _ _ _
    (isUnitary_ofCharacter_of_norm_eq_one _ _ fun _ => norm_torusProduct hd _ _)
    (evenExponent_re m d hd)

end Even

/-! ### The parameter of `Sp_{2n}(ℂ)` and `SO_{2n+1}(ℂ)` -/

section BCParameter

variable (b : Family) {n : ℕ}

/-- `φ : ℂˣ → Ĝ` is a Langlands parameter of `π`: for some unitary character data `χ`,
`π ≅ I(χ)` unitarily and `φ` is conjugate in the dual group to the diagonal parameter of
`χ`. -/
def IsBCParameter (π : HilbertRepresentation.{0, w} (points b n ℂ))
    (φ : ComplexWeil →* points (dualFamily b) n ℂ) : Prop :=
  ∃ d : Fin n → ComplexCharacterData, IsUnitary (dataCharacter d) ∧
    IsUnitaryEquivalent π (bcPrincipalSeries b d) ∧
    ConjugateIn (points (dualFamily b) n ℂ) (dualParameter b (dataCharacter d)) φ

variable {b}

/-- The diagonal parameter of `χ` is a parameter of `I(χ)`. -/
theorem isBCParameter_bcPrincipalSeries (d : Fin n → ComplexCharacterData)
    (hd : IsUnitary (dataCharacter d)) :
    IsBCParameter b (bcPrincipalSeries b d) (dualParameter b (dataCharacter d)) :=
  ⟨d, hd, IsUnitaryEquivalent.refl _, ConjugateIn.refl _⟩

theorem IsBCParameter.conjugate {π : HilbertRepresentation.{0, w} (points b n ℂ)}
    {φ φ' : ComplexWeil →* points (dualFamily b) n ℂ} (h : IsBCParameter b π φ)
    (h' : ConjugateIn (points (dualFamily b) n ℂ) φ φ') : IsBCParameter b π φ' := by
  obtain ⟨d, hd, he, hc⟩ := h
  exact ⟨d, hd, he, hc.trans h'⟩

theorem IsBCParameter.of_isUnitaryEquivalent {π : HilbertRepresentation.{0, w₁} (points b n ℂ)}
    {π' : HilbertRepresentation.{0, w₂} (points b n ℂ)}
    {φ : ComplexWeil →* points (dualFamily b) n ℂ} (h : IsUnitaryEquivalent π π')
    (h' : IsBCParameter b π' φ) : IsBCParameter b π φ := by
  obtain ⟨d, hd, he, hc⟩ := h'
  exact ⟨d, hd, h.trans he, hc⟩

/-- A parameter is continuous. -/
theorem IsBCParameter.continuous {π : HilbertRepresentation.{0, w} (points b n ℂ)}
    {φ : ComplexWeil →* points (dualFamily b) n ℂ} (h : IsBCParameter b π φ) : Continuous φ := by
  obtain ⟨d, -, -, hc⟩ := h
  exact hc.continuous (continuous_bcParameter _ _)

/-- A parameter is bounded. -/
theorem IsBCParameter.isBoundedParameter {π : HilbertRepresentation.{0, w} (points b n ℂ)}
    {φ : ComplexWeil →* points (dualFamily b) n ℂ} (h : IsBCParameter b π φ) :
    IsBoundedParameter φ := by
  obtain ⟨d, hd, -, hc⟩ := h
  exact hc.isBoundedParameter ((isBoundedParameter_bcParameter_iff _ _).mpr hd)

/-- A representation with a parameter is unitary. -/
theorem IsBCParameter.isUnitary {π : HilbertRepresentation.{0, w} (points b n ℂ)}
    {φ : ComplexWeil →* points (dualFamily b) n ℂ} (h : IsBCParameter b π φ) : π.IsUnitary := by
  obtain ⟨d, hd, ⟨e, he⟩, -⟩ := h
  intro g x y
  rw [← e.inner_map_map (π.action g x), he, he, isUnitary_bcPrincipalSeries b d hd g,
    e.inner_map_map]

/-- **Uniqueness**: under disjointness of the unitary principal series, two parameters of the
same representation are conjugate in the dual group. -/
theorem IsBCParameter.conjugateIn (hD : BCPrincipalSeriesDisjointStatement b n)
    {π : HilbertRepresentation.{0, w} (points b n ℂ)}
    {φ φ' : ComplexWeil →* points (dualFamily b) n ℂ} (h : IsBCParameter b π φ)
    (h' : IsBCParameter b π φ') : ConjugateIn (points (dualFamily b) n ℂ) φ φ' := by
  obtain ⟨d, hd, he, hc⟩ := h
  obtain ⟨d', hd', he', hc'⟩ := h'
  have hw := hD d d' hd hd' (he.symm.trans he').isEquivalent
  exact (hc.symm.trans (bcParameter_conjugate _ hw)).trans hc'

/-- **Existence**: under the tempered presentation, every irreducible unitary tempered
representation has a continuous bounded parameter. -/
theorem exists_isBCParameter (hT : BCTemperedPresentationStatement.{w} b n)
    [MeasurableSpace (bcComplex b n).zeroGroup] [BorelSpace (bcComplex b n).zeroGroup]
    (μ₀ : Measure (bcComplex b n).zeroGroup) [Measure.IsHaarMeasure μ₀]
    {π : HilbertRepresentation.{0, w} (points b n ℂ)} (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (ht : IsTempered (bcComplex b n) π μ₀) :
    ∃ φ : ComplexWeil →* points (dualFamily b) n ℂ,
      IsBCParameter b π φ ∧ Continuous φ ∧ IsBoundedParameter φ := by
  obtain ⟨d, hd, he⟩ := hT μ₀ π hi hu ht
  have h : IsBCParameter b π (dualParameter b (dataCharacter d)) := ⟨d, hd, he, ConjugateIn.refl _⟩
  exact ⟨_, h, h.continuous, h.isBoundedParameter⟩

variable (b)

/-- The character data of an irreducible unitary tempered representation, chosen by the
tempered presentation. -/
def bcTemperedData (hT : BCTemperedPresentationStatement.{w} b n)
    [MeasurableSpace (bcComplex b n).zeroGroup] [BorelSpace (bcComplex b n).zeroGroup]
    (μ₀ : Measure (bcComplex b n).zeroGroup) [Measure.IsHaarMeasure μ₀]
    (π : HilbertRepresentation.{0, w} (points b n ℂ)) (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (ht : IsTempered (bcComplex b n) π μ₀) : Fin n → ComplexCharacterData :=
  (hT μ₀ π hi hu ht).choose

/-- **The bounded Langlands parameter** `ℂˣ → Ĝ` of an irreducible unitary tempered
representation of `Sp_{2n}(ℂ)` or `SO_{2n+1}(ℂ)`: the diagonal parameter of the character data
chosen by the tempered presentation. -/
def bcTemperedParameter (hT : BCTemperedPresentationStatement.{w} b n)
    [MeasurableSpace (bcComplex b n).zeroGroup] [BorelSpace (bcComplex b n).zeroGroup]
    (μ₀ : Measure (bcComplex b n).zeroGroup) [Measure.IsHaarMeasure μ₀]
    (π : HilbertRepresentation.{0, w} (points b n ℂ)) (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (ht : IsTempered (bcComplex b n) π μ₀) : ComplexWeil →* points (dualFamily b) n ℂ :=
  dualParameter b (dataCharacter (bcTemperedData b hT μ₀ π hi hu ht))

theorem isBCParameter_bcTemperedParameter (hT : BCTemperedPresentationStatement.{w} b n)
    [MeasurableSpace (bcComplex b n).zeroGroup] [BorelSpace (bcComplex b n).zeroGroup]
    (μ₀ : Measure (bcComplex b n).zeroGroup) [Measure.IsHaarMeasure μ₀]
    (π : HilbertRepresentation.{0, w} (points b n ℂ)) (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (ht : IsTempered (bcComplex b n) π μ₀) :
    IsBCParameter b π (bcTemperedParameter b hT μ₀ π hi hu ht) :=
  ⟨bcTemperedData b hT μ₀ π hi hu ht, (hT μ₀ π hi hu ht).choose_spec.1,
    (hT μ₀ π hi hu ht).choose_spec.2, ConjugateIn.refl _⟩

theorem continuous_bcTemperedParameter (hT : BCTemperedPresentationStatement.{w} b n)
    [MeasurableSpace (bcComplex b n).zeroGroup] [BorelSpace (bcComplex b n).zeroGroup]
    (μ₀ : Measure (bcComplex b n).zeroGroup) [Measure.IsHaarMeasure μ₀]
    (π : HilbertRepresentation.{0, w} (points b n ℂ)) (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (ht : IsTempered (bcComplex b n) π μ₀) : Continuous (bcTemperedParameter b hT μ₀ π hi hu ht) :=
  (isBCParameter_bcTemperedParameter b hT μ₀ π hi hu ht).continuous

theorem isBoundedParameter_bcTemperedParameter (hT : BCTemperedPresentationStatement.{w} b n)
    [MeasurableSpace (bcComplex b n).zeroGroup] [BorelSpace (bcComplex b n).zeroGroup]
    (μ₀ : Measure (bcComplex b n).zeroGroup) [Measure.IsHaarMeasure μ₀]
    (π : HilbertRepresentation.{0, w} (points b n ℂ)) (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (ht : IsTempered (bcComplex b n) π μ₀) :
    IsBoundedParameter (bcTemperedParameter b hT μ₀ π hi hu ht) :=
  (isBCParameter_bcTemperedParameter b hT μ₀ π hi hu ht).isBoundedParameter

end BCParameter

/-! ### The parameter of split `SO_{2m+2}(ℂ)` -/

section EvenParameter

variable (m : ℕ)

/-- `φ : ℂˣ → SO_{2m+2}(ℂ)` is a Langlands parameter of `π`: for some unitary character data
`χ`, `π ≅ I(χ)` unitarily and `φ` is conjugate in `SO_{2m+2}(ℂ)` to the diagonal parameter of
`χ`. -/
def IsEvenParameter (π : HilbertRepresentation.{0, w} (evenSO m true ℂ))
    (φ : ComplexWeil →* evenSO m true ℂ) : Prop :=
  ∃ d : Fin (m + 1) → ComplexCharacterData, IsUnitary (dataCharacter d) ∧
    IsUnitaryEquivalent π (evenPrincipalSeries m d) ∧
    ConjugateIn (evenSO m true ℂ) (evenParameter m (dataCharacter d)) φ

variable {m}

theorem isEvenParameter_evenPrincipalSeries (d : Fin (m + 1) → ComplexCharacterData)
    (hd : IsUnitary (dataCharacter d)) :
    IsEvenParameter m (evenPrincipalSeries m d) (evenParameter m (dataCharacter d)) :=
  ⟨d, hd, IsUnitaryEquivalent.refl _, ConjugateIn.refl _⟩

theorem IsEvenParameter.conjugate {π : HilbertRepresentation.{0, w} (evenSO m true ℂ)}
    {φ φ' : ComplexWeil →* evenSO m true ℂ} (h : IsEvenParameter m π φ)
    (h' : ConjugateIn (evenSO m true ℂ) φ φ') : IsEvenParameter m π φ' := by
  obtain ⟨d, hd, he, hc⟩ := h
  exact ⟨d, hd, he, hc.trans h'⟩

theorem IsEvenParameter.of_isUnitaryEquivalent
    {π : HilbertRepresentation.{0, w₁} (evenSO m true ℂ)}
    {π' : HilbertRepresentation.{0, w₂} (evenSO m true ℂ)}
    {φ : ComplexWeil →* evenSO m true ℂ} (h : IsUnitaryEquivalent π π')
    (h' : IsEvenParameter m π' φ) : IsEvenParameter m π φ := by
  obtain ⟨d, hd, he, hc⟩ := h'
  exact ⟨d, hd, h.trans he, hc⟩

theorem IsEvenParameter.continuous {π : HilbertRepresentation.{0, w} (evenSO m true ℂ)}
    {φ : ComplexWeil →* evenSO m true ℂ} (h : IsEvenParameter m π φ) : Continuous φ := by
  obtain ⟨d, -, -, hc⟩ := h
  exact hc.continuous (continuous_evenParameter _ _)

theorem IsEvenParameter.isBoundedParameter {π : HilbertRepresentation.{0, w} (evenSO m true ℂ)}
    {φ : ComplexWeil →* evenSO m true ℂ} (h : IsEvenParameter m π φ) : IsBoundedParameter φ := by
  obtain ⟨d, hd, -, hc⟩ := h
  exact hc.isBoundedParameter ((isBoundedParameter_evenParameter_iff _ _).mpr hd)

theorem IsEvenParameter.isUnitary {π : HilbertRepresentation.{0, w} (evenSO m true ℂ)}
    {φ : ComplexWeil →* evenSO m true ℂ} (h : IsEvenParameter m π φ) : π.IsUnitary := by
  obtain ⟨d, hd, ⟨e, he⟩, -⟩ := h
  intro g x y
  rw [← e.inner_map_map (π.action g x), he, he, isUnitary_evenPrincipalSeries m d hd g,
    e.inner_map_map]

/-- **Uniqueness** for split `SO_{2m+2}(ℂ)`: under disjointness, two parameters of the same
representation are conjugate in `SO_{2m+2}(ℂ)`. -/
theorem IsEvenParameter.conjugateIn (hD : EvenPrincipalSeriesDisjointStatement m)
    {π : HilbertRepresentation.{0, w} (evenSO m true ℂ)} {φ φ' : ComplexWeil →* evenSO m true ℂ}
    (h : IsEvenParameter m π φ) (h' : IsEvenParameter m π φ') :
    ConjugateIn (evenSO m true ℂ) φ φ' := by
  obtain ⟨d, hd, he, hc⟩ := h
  obtain ⟨d', hd', he', hc'⟩ := h'
  have hw := hD d d' hd hd' (he.symm.trans he').isEquivalent
  exact (hc.symm.trans (evenParameter_conjugate _ hw)).trans hc'

/-- In particular the two parameters lie in the same `O_{2m+2}(ℂ)`-orbit. -/
theorem IsEvenParameter.conjugateIn_orthogonal (hD : EvenPrincipalSeriesDisjointStatement m)
    {π : HilbertRepresentation.{0, w} (evenSO m true ℂ)} {φ φ' : ComplexWeil →* evenSO m true ℂ}
    (h : IsEvenParameter m π φ) (h' : IsEvenParameter m π φ') :
    ConjugateIn (evenO m true ℂ) φ φ' :=
  (h.conjugateIn hD h').mono inf_le_left

theorem exists_isEvenParameter (hT : EvenTemperedPresentationStatement.{w} m)
    [MeasurableSpace (specialComplex m).zeroGroup] [BorelSpace (specialComplex m).zeroGroup]
    (μ₀ : Measure (specialComplex m).zeroGroup) [Measure.IsHaarMeasure μ₀]
    {π : HilbertRepresentation.{0, w} (evenSO m true ℂ)} (hi : π.IsIrreducible)
    (hu : π.IsUnitary) (ht : IsTempered (specialComplex m) π μ₀) :
    ∃ φ : ComplexWeil →* evenSO m true ℂ,
      IsEvenParameter m π φ ∧ Continuous φ ∧ IsBoundedParameter φ := by
  obtain ⟨d, hd, he⟩ := hT μ₀ π hi hu ht
  have h : IsEvenParameter m π (evenParameter m (dataCharacter d)) :=
    ⟨d, hd, he, ConjugateIn.refl _⟩
  exact ⟨_, h, h.continuous, h.isBoundedParameter⟩

variable (m)

/-- The character data of an irreducible unitary tempered representation of split
`SO_{2m+2}(ℂ)`, chosen by the tempered presentation. -/
def evenTemperedData (hT : EvenTemperedPresentationStatement.{w} m)
    [MeasurableSpace (specialComplex m).zeroGroup] [BorelSpace (specialComplex m).zeroGroup]
    (μ₀ : Measure (specialComplex m).zeroGroup) [Measure.IsHaarMeasure μ₀]
    (π : HilbertRepresentation.{0, w} (evenSO m true ℂ)) (hi : π.IsIrreducible)
    (hu : π.IsUnitary) (ht : IsTempered (specialComplex m) π μ₀) :
    Fin (m + 1) → ComplexCharacterData :=
  (hT μ₀ π hi hu ht).choose

/-- **The bounded Langlands parameter** `ℂˣ → SO_{2m+2}(ℂ)` of an irreducible unitary tempered
representation of split `SO_{2m+2}(ℂ)`. -/
def evenTemperedParameter (hT : EvenTemperedPresentationStatement.{w} m)
    [MeasurableSpace (specialComplex m).zeroGroup] [BorelSpace (specialComplex m).zeroGroup]
    (μ₀ : Measure (specialComplex m).zeroGroup) [Measure.IsHaarMeasure μ₀]
    (π : HilbertRepresentation.{0, w} (evenSO m true ℂ)) (hi : π.IsIrreducible)
    (hu : π.IsUnitary) (ht : IsTempered (specialComplex m) π μ₀) :
    ComplexWeil →* evenSO m true ℂ :=
  evenParameter m (dataCharacter (evenTemperedData m hT μ₀ π hi hu ht))

theorem isEvenParameter_evenTemperedParameter (hT : EvenTemperedPresentationStatement.{w} m)
    [MeasurableSpace (specialComplex m).zeroGroup] [BorelSpace (specialComplex m).zeroGroup]
    (μ₀ : Measure (specialComplex m).zeroGroup) [Measure.IsHaarMeasure μ₀]
    (π : HilbertRepresentation.{0, w} (evenSO m true ℂ)) (hi : π.IsIrreducible)
    (hu : π.IsUnitary) (ht : IsTempered (specialComplex m) π μ₀) :
    IsEvenParameter m π (evenTemperedParameter m hT μ₀ π hi hu ht) :=
  ⟨evenTemperedData m hT μ₀ π hi hu ht, (hT μ₀ π hi hu ht).choose_spec.1,
    (hT μ₀ π hi hu ht).choose_spec.2, ConjugateIn.refl _⟩

theorem continuous_evenTemperedParameter (hT : EvenTemperedPresentationStatement.{w} m)
    [MeasurableSpace (specialComplex m).zeroGroup] [BorelSpace (specialComplex m).zeroGroup]
    (μ₀ : Measure (specialComplex m).zeroGroup) [Measure.IsHaarMeasure μ₀]
    (π : HilbertRepresentation.{0, w} (evenSO m true ℂ)) (hi : π.IsIrreducible)
    (hu : π.IsUnitary) (ht : IsTempered (specialComplex m) π μ₀) :
    Continuous (evenTemperedParameter m hT μ₀ π hi hu ht) :=
  (isEvenParameter_evenTemperedParameter m hT μ₀ π hi hu ht).continuous

theorem isBoundedParameter_evenTemperedParameter (hT : EvenTemperedPresentationStatement.{w} m)
    [MeasurableSpace (specialComplex m).zeroGroup] [BorelSpace (specialComplex m).zeroGroup]
    (μ₀ : Measure (specialComplex m).zeroGroup) [Measure.IsHaarMeasure μ₀]
    (π : HilbertRepresentation.{0, w} (evenSO m true ℂ)) (hi : π.IsIrreducible)
    (hu : π.IsUnitary) (ht : IsTempered (specialComplex m) π μ₀) :
    IsBoundedParameter (evenTemperedParameter m hT μ₀ π hi hu ht) :=
  (isEvenParameter_evenTemperedParameter m hT μ₀ π hi hu ht).isBoundedParameter

end EvenParameter

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
