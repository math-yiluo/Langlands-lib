import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviBlockParameters
import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalLeviParameter

/-! # Tempered parameters for complex symplectic and odd orthogonal Levi groups

The homomorphism into the dual Levi remembers the individual block labels.
Its image in the ambient dual group has a bounded diagonal representative.
The existence theorem uses the independent general linear and residual
classification statements on the factors of an arbitrary tempered inducing datum.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SplitBC.LeviBlocks SelfDualBlocks ClassicalForm Langlands.Weil.Archimedean
  Langlands.RealReductive MeasureTheory ArchimedeanGLFactor
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix

universe w

variable {n : ℕ}

/-- A purely imaginary exponent gives a unitary character of the complex Weil group. -/
theorem norm_character_of_exponent_re_zero {d : ComplexCharacterData}
    (hd : d.exponent.re = 0) (z : ComplexWeil) : ‖(d.character z : ℂ)‖ = 1 := by
  have hp : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
  rw [d.character_eq, norm_mul, norm_zpow, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hp, div_self hp.ne', one_zpow, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hp]
  simp [hd]

/-- Ordered characters representing the general linear parameter of `τ`.
The list belongs to the Hilbert representation via the infinitesimal equivalence
with the block in `IsComplexHilbertParameter`. -/
def IsGLCharacterParameter (τ : HilbertRepresentation.{0, w}
    (Matrix.GeneralLinearGroup (Fin n) ℂ)) (χ : TorusCharacter n) : Prop :=
  ∃ (ds : List ComplexCharacterData) (h : ds.length = n),
    IsComplexHilbertParameter τ ds ∧ IsBoundedComplex ds ∧
    χ = dataCharacter (fun i => ds.get (Fin.cast h.symm i))

theorem IsGLCharacterParameter.unitary
    {τ : HilbertRepresentation.{0, w} (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    {χ : TorusCharacter n} (hχ : IsGLCharacterParameter τ χ) : IsUnitary χ := by
  obtain ⟨ds, h, _, hb, rfl⟩ := hχ
  intro i z
  exact norm_character_of_exponent_re_zero
    (hb _ (List.get_mem ds (Fin.cast h.symm i))) z

theorem exists_glCharacterParameter
    {τ : HilbertRepresentation.{0, w} (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    (hτ : ∃ ds, IsComplexHilbertParameter τ ds ∧ IsBoundedComplex ds) :
    ∃ χ, IsGLCharacterParameter τ χ := by
  obtain ⟨ds, hh, hb⟩ := hτ
  have hl : ds.length = n := by
    obtain ⟨_, _, _, h⟩ := hh
    exact h.1
  exact ⟨_, ds, hl, hh, hb, rfl⟩

/-- The diagonal general linear parameter is continuous, including in rank zero. -/
theorem continuous_glParameter (χ : TorusCharacter n) : Continuous (glParameter χ) := by
  have h : Continuous fun z => (glParameter χ z : Matrix (Fin n) (Fin n) ℂ) :=
    Continuous.matrix_diagonal (continuous_pi fun i =>
      Units.continuous_val.comp (map_continuous (χ i)))
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  have he : (fun z => ((glParameter χ z)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ).val) =
      fun z => (glParameter χ z⁻¹).val := by
    funext z
    rw [map_inv]
  rw [he]
  exact h.comp continuous_inv

theorem norm_glParameter_le {χ : TorusCharacter n} (hχ : IsUnitary χ)
    (z : ComplexWeil) (i j : Fin n) : ‖(glParameter χ z).val i j‖ ≤ 1 := by
  rw [coe_glParameter]
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, hχ i z]
  · rw [Matrix.diagonal_apply_ne _ h, norm_zero]
    exact zero_le_one

variable (c : EvenOrthogonal.Cuts n) (b : Family)

/-- Target of the labelled parameter, in the block coordinates of the dual Levi. -/
abbrev BCDualLevi := c.Blocks ℂ × points (dualFamily b) (n - c.last) ℂ

/-- A Weil homomorphism with one general linear coordinate per block and a residual
coordinate. Its composition with the inclusion of the dual Levi is `leviParameter`. -/
def bcLeviWeil (χ : ∀ k : c.ends, TorusCharacter (c.width k))
    (ψ : ComplexWeil →* points (dualFamily b) (n - c.last) ℂ) : ComplexWeil →* BCDualLevi c b :=
  (MonoidHom.pi fun k => glParameter (χ k)).prod ψ

theorem bcLeviWeil_block (χ : ∀ k : c.ends, TorusCharacter (c.width k))
    (ψ : ComplexWeil →* points (dualFamily b) (n - c.last) ℂ) (z : ComplexWeil) (k : c.ends) :
    (bcLeviWeil c b χ ψ z).1 k = glParameter (χ k) z := rfl

theorem bcLeviWeil_residual (χ : ∀ k : c.ends, TorusCharacter (c.width k))
    (ψ : ComplexWeil →* points (dualFamily b) (n - c.last) ℂ) (z : ComplexWeil) :
    (bcLeviWeil c b χ ψ z).2 = ψ z := rfl

theorem bcLeviWeil_ambient (χ : ∀ k : c.ends, TorusCharacter (c.width k))
    (ψ : ComplexWeil →* points (dualFamily b) (n - c.last) ℂ) :
    (leviEmbedding c (dualFamily b)).comp (bcLeviWeil c b χ ψ) =
      leviParameter c (dualFamily b) (fun k => glParameter (χ k)) ψ := rfl

theorem continuous_bcLeviWeil (χ : ∀ k : c.ends, TorusCharacter (c.width k))
    {ψ : ComplexWeil →* points (dualFamily b) (n - c.last) ℂ} (hψ : Continuous ψ) :
    Continuous (bcLeviWeil c b χ ψ) :=
  (continuous_pi fun k => continuous_glParameter (χ k)).prodMk hψ

/-- Assemble the ordered GL characters with the residual torus character. -/
theorem isUnitary_assembleCharacter {χ : ∀ k : c.ends, TorusCharacter (c.width k)}
    {δ : TorusCharacter (n - c.last)} (hχ : ∀ k, IsUnitary (χ k)) (hδ : IsUnitary δ) :
    IsUnitary (assembleCharacter c χ δ) := by
  intro i z
  unfold assembleCharacter
  split
  · exact hχ _ _ z
  · exact hδ _ z

/-- The standard image of the labelled parameter is conjugate to the diagonal
parameter obtained by concatenating block and residual torus coordinates. -/
theorem bcLeviWeil_conjugate (χ : ∀ k : c.ends, TorusCharacter (c.width k))
    {δ : TorusCharacter (n - c.last)}
    {ψ : ComplexWeil →* points (dualFamily b) (n - c.last) ℂ}
    (hψ : ConjugateIn (points (dualFamily b) (n - c.last) ℂ) (dualParameter b δ) ψ) :
    ConjugateIn (points (dualFamily b) n ℂ) (dualParameter b (assembleCharacter c χ δ))
      ((leviEmbedding c (dualFamily b)).comp (bcLeviWeil c b χ ψ)) := by
  rw [bcLeviWeil_ambient]
  have he := leviParameter_bcParameter c (dualFamily b) (assembleCharacter c χ δ)
  simp only [blockCharacter_assembleCharacter, residualCharacter_assembleCharacter] at he
  unfold dualParameter
  rw [← he]
  exact conjugateIn_leviParameter c (dualFamily b)
    (fun k => ⟨1, fun z => by rw [one_mul, inv_one, mul_one]⟩) hψ

/-- The input representation has tempered factors realizing this labelled homomorphism
via the complex GL correspondence and the residual principal series correspondence. -/
def IsBCLeviParameter (π : HilbertRepresentation.{0, w}
    (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviSubgroup)
    (φ : ComplexWeil →* BCDualLevi c b) : Prop :=
  ∃ (τ : ∀ k : c.ends, HilbertRepresentation.{0, w}
        (Matrix.GeneralLinearGroup (Fin (c.width k)) ℂ))
    (σ : HilbertRepresentation.{0, w} (points b (n - c.last) ℂ))
    (χ : ∀ k : c.ends, TorusCharacter (c.width k))
    (ψ : ComplexWeil →* points (dualFamily b) (n - c.last) ℂ),
    IsHilbertBlockModel _ _ (bcLeviEquiv b n ℂ (isPositive_ofStar_complexMatrix _) c) π τ σ ∧
    (∀ k, IsIrreducibleUnitaryTempered (glComplex (c.width k)) (τ k) ∧
      IsGLCharacterParameter (τ k) (χ k)) ∧
    IsIrreducibleUnitaryTempered (bcComplex b (n - c.last)) σ ∧
    IsBCParameter b σ ψ ∧ φ = bcLeviWeil c b χ ψ

/-- Uniform entry bounds on all labelled GL coordinates and on the residual parameter. -/
def BoundedBCLevi (φ : ComplexWeil →* BCDualLevi c b) : Prop :=
  (∀ z (k : c.ends) (i j : Fin (c.width k)), ‖((φ z).1 k).val i j‖ ≤ 1) ∧
    IsBoundedParameter ((MonoidHom.snd _ _).comp φ)

section Properties

variable {c b}
    {π : HilbertRepresentation.{0, w}
      (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviSubgroup}
    {φ : ComplexWeil →* BCDualLevi c b}

theorem IsBCLeviParameter.continuous (h : IsBCLeviParameter c b π φ) : Continuous φ := by
  obtain ⟨_, _, χ, _, _, _, _, hψ, rfl⟩ := h
  exact continuous_bcLeviWeil c b χ hψ.continuous

theorem IsBCLeviParameter.bounded (h : IsBCLeviParameter c b π φ) : BoundedBCLevi c b φ := by
  obtain ⟨τ, σ, χ, ψ, _, hτ, _, hψ, rfl⟩ := h
  exact ⟨fun z k i j => norm_glParameter_le (hτ k).2.unitary z i j, hψ.isBoundedParameter⟩

theorem IsBCLeviParameter.ambient (h : IsBCLeviParameter c b π φ) :
    Continuous ((leviEmbedding c (dualFamily b)).comp φ) ∧
      IsBoundedParameter ((leviEmbedding c (dualFamily b)).comp φ) := by
  obtain ⟨τ, σ, χ, ψ, _, hτ, _, ⟨d, hd, _, hψ⟩, rfl⟩ := h
  have hc := bcLeviWeil_conjugate c b χ hψ
  have hu := isUnitary_assembleCharacter c (fun k => (hτ k).2.unitary) hd
  exact ⟨hc.continuous (continuous_bcParameter _ _),
    hc.isBoundedParameter ((isBoundedParameter_bcParameter_iff _ _).mpr hu)⟩

end Properties

/-- Starting with a tempered representation of the entire Levi, construct a bounded
parameter in the labelled dual product. The two hypotheses on the correspondence
are imposed on GL and the residual group separately. -/
theorem exists_isBCLeviParameter (hGL : TemperedGLParameterStatement.{w})
    (hT : BCTemperedPresentationStatement.{w} b (n - c.last))
    (π : HilbertRepresentation.{0, w}
      (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviSubgroup)
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible)
    [MeasurableSpace
      (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup.zeroGroup]
    [BorelSpace (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup.zeroGroup]
    (μ : Measure
      (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup.zeroGroup)
    [μ.IsHaarMeasure]
    (hπ : IsTempered (bcStandard b n ℂ (isPositive_ofStar_complexMatrix _) c).pair.leviGroup π μ) :
    ∃ φ, IsBCLeviParameter c b π φ ∧ Continuous φ ∧ BoundedBCLevi c b φ := by
  obtain ⟨τ, σ, hB, hτ, hσ⟩ := bcComplex_exists_temperedBlocks b c hGL π hπu hπi μ hπ
  choose χ hχ using fun k => exists_glCharacterParameter (hτ k).2
  let : MeasurableSpace (bcComplex b (n - c.last)).zeroGroup := borel _
  have : BorelSpace (bcComplex b (n - c.last)).zeroGroup := ⟨rfl⟩
  have := (bcComplex b (n - c.last)).locallyCompactSpace_zeroGroup
  obtain ⟨ψ, hψ, _, _⟩ := exists_isBCParameter hT Measure.haar hσ.2.1 hσ.1
    (hσ.2.2 Measure.haar inferInstance)
  have h : IsBCLeviParameter c b π (bcLeviWeil c b χ ψ) :=
    ⟨τ, σ, χ, ψ, hB, fun k => ⟨(hτ k).1, hχ k⟩, hσ, hψ, rfl⟩
  exact ⟨_, h, h.continuous, h.bounded⟩

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
