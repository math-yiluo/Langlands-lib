import Langlands.BaseChange.ResidualTraceCuspidal
import Langlands.BaseChange.OrbitalIntegralPositivity
import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.Representation.Jacquet.SlopeDiscriminant
import Langlands.Group.GL.LocalFieldTopology

/-!
# Orbital integrals of the residual trace test function

Let `γ₀` be an integral `n × n` matrix (`n = m + 1`) whose reduction has an irreducible
characteristic polynomial. For `γ` in the residual neighbourhood of `γ₀`, every `x` with
`x⁻¹ γ x` in the same neighbourhood has determinant `z ^ n` times a unit. Over a nonarchimedean
local field, an unramified `κ` with `κ ^ n = 1` is therefore trivial on `det x`. If moreover `F`
has characteristic zero, then `γ` is regular elliptic. If in addition the reduction of `γ₀` is
invertible, then the `κ`-orbital integral of the residual trace test function at `γ` is
nonzero. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.ResidualTrace

open ValuativeRel Matrix AffineGeneric IntegralMatrixReduction MeasureTheory GeneralLinear
  HarmonicAnalysis JacquetLanglands QuotientIntegration TraceFormula

universe u

variable {F : Type u} [Field F] [ValuativeRel F] {m : ℕ}

local notation "v" => ValuativeRel.valuation F

/-- **Lattice lemma.** If `γ` and `x⁻¹ γ x` both lie in the residual neighbourhood of an
integral `γ₀` whose reduction has an irreducible characteristic polynomial, then
`det x = z ^ n · d` with `d` a unit of the valuation ring. -/
theorem exists_det_eq_pow_mul {γ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hγ₀ : IsIntegralMatrix γ₀) (hirr : Irreducible (reduce γ₀).charpoly)
    {γ x : GeneralLinear (m + 1) F} (hγ : γ ∈ residualNbhd γ₀)
    (hy : x⁻¹ * γ * x ∈ residualNbhd γ₀) :
    ∃ z d : Fˣ, v (d : F) = 1 ∧ GeneralLinear.determinant x = z ^ (m + 1) * d := by
  classical
  set X : Matrix (Fin (m + 1)) (Fin (m + 1)) F := (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    with hX
  obtain ⟨⟨i0, j0⟩, -, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))) (fun ij => v (X ij.1 ij.2))
    Finset.univ_nonempty
  have hmax' : ∀ i j, v (X i j) ≤ v (X i0 j0) := fun i j => hmax ⟨i, j⟩ (Finset.mem_univ _)
  have hz : X i0 j0 ≠ 0 := by
    intro h0
    have hX0 : X = 0 := by
      ext i j
      have h := hmax' i j
      rw [h0, Valuation.map_zero] at h
      exact (Valuation.zero_iff _).mp (le_antisymm h zero_le)
    have hdet : X.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero x
    rw [hX0, Matrix.det_zero] at hdet
    exact hdet rfl
  set z : F := X i0 j0 with hzdef
  have hvz : 0 < v z := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz)
  set G : Matrix (Fin (m + 1)) (Fin (m + 1)) F := z⁻¹ • X with hG
  have hGi : IsIntegralMatrix G := by
    intro i j
    rw [hG, Matrix.smul_apply, smul_eq_mul, Valuation.map_mul, map_inv₀]
    exact (inv_mul_le_one₀ hvz).mpr (hmax' i j)
  have hGne : reduce G ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 i0) j0
    change resOf (G i0 j0) = 0 at h
    rw [hG, Matrix.smul_apply, smul_eq_mul, ← hzdef, inv_mul_cancel₀ hz, resOf_one] at h
    exact one_ne_zero h
  have hγi := isIntegralMatrix_of_mem hγ₀ hγ
  have hyi := isIntegralMatrix_of_mem hγ₀ hy
  have hint : (γ : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * G =
      G * ((x⁻¹ * γ * x : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) := by
    have hgx : (γ : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * X =
        X * ((x⁻¹ * γ * x : GeneralLinear (m + 1) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) := by
      rw [hX, ← Units.val_mul, ← Units.val_mul, ← mul_assoc, mul_inv_cancel_left]
    rw [hG, Matrix.mul_smul, Matrix.smul_mul, hgx]
  have hred : reduce γ₀ * reduce G = reduce G * reduce γ₀ := by
    have h := congrArg reduce hint
    rwa [reduce_mul hγi hGi, reduce_mul hGi hyi, reduce_of_mem hγ₀ hγ,
      reduce_of_mem hγ₀ hy] at h
  have hdetG : (reduce G).det ≠ 0 :=
    IrreducibleCharpoly.det_ne_zero_of_mul_eq_mul _ _ _ hirr hred hGne
  have hvG : v G.det = 1 := valuation_det_eq_one hGi hdetG
  have hG0 : G.det ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hvG
    exact zero_ne_one hvG
  refine ⟨Units.mk0 z hz, Units.mk0 G.det hG0, hvG, ?_⟩
  ext
  have hXG : X = z • G := by rw [hG, smul_smul, mul_inv_cancel₀ hz, one_smul]
  rw [Matrix.GeneralLinearGroup.val_det_apply, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_mk0, Units.val_mk0, ← hX, hXG, Matrix.det_smul, Fintype.card_fin]

section Topology

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- An unramified character `κ` with `κ ^ n = 1` is trivial on `det x` whenever `γ` and
`x⁻¹ γ x` both lie in the residual neighbourhood of an integral `γ₀` whose reduction has an
irreducible characteristic polynomial. -/
theorem kappa_det_eq_one {κ : Fˣ →* Circle}
    (hκu : ∀ x : Fˣ, LocalField.residueNormalizedAbsoluteValue F (x : F) = 1 → κ x = 1)
    (hκn : κ ^ (m + 1) = 1) {γ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hγ₀ : IsIntegralMatrix γ₀) (hirr : Irreducible (reduce γ₀).charpoly)
    {γ x : GeneralLinear (m + 1) F} (hγ : γ ∈ residualNbhd γ₀)
    (hy : x⁻¹ * γ * x ∈ residualNbhd γ₀) :
    κ (GeneralLinear.determinant x) = 1 := by
  obtain ⟨z, d, hd, hdet⟩ := exists_det_eq_pow_mul hγ₀ hirr hγ hy
  have hzn : κ z ^ (m + 1) = 1 := by
    rw [← MonoidHom.pow_apply, hκn, MonoidHom.one_apply]
  have hκd : κ d = 1 := by
    apply hκu
    rw [Langlands.Jacquet.residueNormalizedAbsoluteValue_eq_of_valuation_eq (y := 1)
      (by rw [hd, map_one]), map_one]
  rw [hdet, map_mul, map_pow, hzn, hκd, one_mul]

/-- For an unramified `κ` with `κ ^ n = 1`, `κ ∘ det` is trivial on the centralizer of every
element of the residual neighbourhood of an integral `γ₀` whose reduction has an irreducible
characteristic polynomial. -/
theorem kappa_det_centralizer {κ : Fˣ →* Circle}
    (hκu : ∀ x : Fˣ, LocalField.residueNormalizedAbsoluteValue F (x : F) = 1 → κ x = 1)
    (hκn : κ ^ (m + 1) = 1) {γ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hγ₀ : IsIntegralMatrix γ₀) (hirr : Irreducible (reduce γ₀).charpoly)
    {γ : GeneralLinear (m + 1) F} (hγ : γ ∈ residualNbhd γ₀) :
    ∀ c ∈ glCentralizer γ, κ (GeneralLinear.determinant c) = 1 := by
  intro c hc
  have hc' : c⁻¹ * γ * c = γ := hc
  exact kappa_det_eq_one hκu hκn hγ₀ hirr hγ (by rw [hc']; exact hγ)

/-- In characteristic zero, every element of the residual neighbourhood of an integral `γ₀`
whose reduction has an irreducible characteristic polynomial is regular elliptic. -/
theorem isRegularElliptic_of_mem [CharZero F] {γ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hγ₀ : IsIntegralMatrix γ₀) (hirr : Irreducible (reduce γ₀).charpoly)
    {γ : GeneralLinear (m + 1) F} (hγ : γ ∈ residualNbhd γ₀) : IsRegularElliptic γ := by
  have h : Irreducible (γ : Matrix (Fin (m + 1)) (Fin (m + 1)) F).charpoly :=
    irreducible_charpoly_of_reduce (isIntegralMatrix_of_mem hγ₀ hγ)
      (by rwa [reduce_of_mem hγ₀ hγ])
  exact ⟨h.separable, h⟩

variable (ϖ : Fˣ)

/-- The indicator function of the residual neighbourhood of an integral `γ₀` with invertible
reduction, as a Schwartz–Bruhat function. -/
def indicatorTest {γ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hγ₀ : IsIntegralMatrix γ₀)
    (hdet : (reduce γ₀).det ≠ 0) : SchwartzBruhat (GeneralLinear (m + 1) F) :=
  ⟨testFunction γ₀ ϖ 1, isLocallyConstant_testFunction ϖ 1,
    hasCompactSupport_testFunction ϖ 1 hγ₀ hdet⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem testFunction_one_of_mem {γ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    {g : GeneralLinear (m + 1) F} (hg : g ∈ residualNbhd γ₀) :
    testFunction γ₀ ϖ 1 g = 1 := by
  rw [testFunction_of_mem ϖ 1 hg, AddChar.one_apply]

attribute [local instance high] leftQuotientMeasurableSpace in
open scoped ComplexOrder in
/-- **Orbital nonvanishing.** Let `F` be a nonarchimedean local field of characteristic zero,
`κ` unramified with `κ ^ n = 1`, and `γ₀` integral with invertible reduction whose
characteristic polynomial is irreducible. For `γ` in the residual neighbourhood of `γ₀`, the
`κ`-orbital integral of `testFunction γ₀ ϖ χ` at `γ` is nonzero for every `ϖ`, every additive
character `χ`, every Haar measure on `GL_n(F)`, every right Haar measure on the centralizer of
`γ` and every compatible quotient measure. -/
theorem kappaOrbitalIntegral_testFunction_ne_zero [CharZero F]
    [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
    {κ : Fˣ →* Circle}
    (hκu : ∀ x : Fˣ, LocalField.residueNormalizedAbsoluteValue F (x : F) = 1 → κ x = 1)
    (hκn : κ ^ (m + 1) = 1) (χ : AddChar (Residue F) ℂ)
    {γ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hγ₀ : IsIntegralMatrix γ₀) (hdet : (reduce γ₀).det ≠ 0)
    (hirr : Irreducible (reduce γ₀).charpoly)
    {γ : GeneralLinear (m + 1) F} (hγ : γ ∈ residualNbhd γ₀)
    (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure]
    (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
    (νγ : Measure (LeftQuotient (glCentralizer γ)))
    (hcompat : IsCompatible (glCentralizer γ) μ μγ νγ) :
    kappaOrbitalIntegral κ γ νγ (testFunction γ₀ ϖ χ) ≠ 0 := by
  obtain rfl : ‹MeasurableSpace (GeneralLinear (m + 1) F)› = borel _ := BorelSpace.measurable_eq
  have hrs : IsRegularSemisimple γ := (isRegularElliptic_of_mem hγ₀ hirr hγ).1
  let f₀ := indicatorTest ϖ hγ₀ hdet
  have hf₀ : ∀ g, f₀ g = testFunction γ₀ ϖ 1 g := fun _ => rfl
  have hcent : ∀ c ∈ glCentralizer γ, (κ.comp GeneralLinear.determinant) c = 1 :=
    kappa_det_centralizer hκu hκn hγ₀ hirr hγ
  have hkey (x : GeneralLinear (m + 1) F) :
      ((κ.comp GeneralLinear.determinant x : Circle) : ℂ) * testFunction γ₀ ϖ χ (x⁻¹ * γ * x) =
        testFunction γ₀ ϖ χ γ * f₀ (x⁻¹ * γ * x) := by
    rw [hf₀]
    by_cases hx : x⁻¹ * γ * x ∈ residualNbhd γ₀
    · have htr : ((x⁻¹ * γ * x : GeneralLinear (m + 1) F) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) F).trace =
          (γ : Matrix (Fin (m + 1)) (Fin (m + 1)) F).trace := by
        rw [Units.val_mul, Units.val_mul]
        exact Matrix.trace_units_conj' x _
      rw [MonoidHom.comp_apply, kappa_det_eq_one hκu hκn hγ₀ hirr hγ hx, Circle.coe_one,
        one_mul, testFunction_eq_of_trace_eq ϖ χ hx hγ htr, testFunction_one_of_mem ϖ hx,
        mul_one]
    · rw [testFunction_of_not_mem ϖ χ hx, testFunction_of_not_mem ϖ 1 hx, mul_zero, mul_zero]
  have heq : kappaOrbitalIntegral κ γ νγ (testFunction γ₀ ϖ χ) =
      testFunction γ₀ ϖ χ γ * orbitalIntegral γ νγ ⇑f₀ := by
    rw [kappaOrbitalIntegral]
    split_ifs
    simp only [weightedOrbitalIntegral, orbitalIntegral, twistedOrbitalIntegral]
    rw [← integral_const_mul]
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      simp only [weightedOrbitFunction_mk, twistedOrbitFunction_mk, MonoidHom.id_apply]
      exact hkey x
  have hnonneg (g : GeneralLinear (m + 1) F) : 0 ≤ f₀ g := by
    rw [hf₀]
    by_cases hg : g ∈ residualNbhd γ₀
    · rw [testFunction_one_of_mem ϖ hg]
      exact zero_le_one
    · rw [testFunction_of_not_mem ϖ 1 hg]
  have hpos : 0 < f₀ γ := by
    rw [hf₀, testFunction_one_of_mem ϖ hγ]
    exact zero_lt_one
  rw [heq]
  exact mul_ne_zero (testFunction_ne_zero ϖ χ hγ)
    (orbitalIntegralPositivity F (m + 1) μ inferInstance f₀ γ hrs hnonneg hpos μγ νγ
      hcompat).ne'

end Topology

end Langlands.BaseChange.ResidualTrace
