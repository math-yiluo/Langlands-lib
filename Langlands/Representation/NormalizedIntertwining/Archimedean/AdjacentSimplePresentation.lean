import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.GLOneBlockCharacter
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistenceInputs
import Langlands.LocalFactor.ComplexCharacterExistence

/-!
# Presentations of simple intertwining operators for blocks of size one

For `F = ℝ` and `F = ℂ`, every Haar measure, every block shape whose blocks have size one, every
family of irreducible admissible blocks and every simple transposition `(i i+1)`, the operator
`M((i i+1), π, ·)` has a presentation. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open BlockShape

variable {F : Type} [RCLike F]

/-! ### Characters of irreducible admissible blocks of `GL_1(F)` -/

/-- Every element of `GL_1(F)` is the scalar matrix of its determinant. -/
theorem GLOneBlock.scalar_det (g : Langlands.GeneralLinear 1 F) :
    GeneralLinear.scalar (Matrix.GeneralLinearGroup.det g) = g := by
  apply Units.ext
  ext a b
  fin_cases a
  fin_cases b
  simp [GeneralLinear.scalar, Matrix.det_unique]

theorem GLOneBlock.continuous_scalar :
    Continuous (GeneralLinear.scalar : Fˣ → Langlands.GeneralLinear 1 F) := by
  have h : Continuous fun x : Fˣ =>
      ((GeneralLinear.scalar x : Langlands.GeneralLinear 1 F) : Matrix (Fin 1) (Fin 1) F) := by
    apply continuous_pi
    intro a
    apply continuous_pi
    intro b
    fin_cases a
    fin_cases b
    simpa [GeneralLinear.scalar] using Units.continuous_val
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  simp_rw [← map_inv]
  exact h.comp continuous_inv

/-- An irreducible admissible block of `GL_1(F)` is given by a continuous character `η` of `Fˣ`:
the function `η ∘ det` lies in the block and every `K`-finite vector `v` of the block is
`v(g) = η(det g) v(1)`. -/
theorem GLOneBlock.exists_continuousCharacter (b : Block F 1) (hb : b.IsIrreducibleAdmissible) :
    ∃ η : Fˣ →ₜ* ℂˣ, (fun g => (η (Matrix.GeneralLinearGroup.det g) : ℂ)) ∈ b.space ∧
      ∀ (v : b.KFinite) g, v.val g = (η (Matrix.GeneralLinearGroup.det g) : ℂ) * v.val 1 := by
  obtain ⟨χ, hχK, hχ1, hχmul, hχspan⟩ := GLOneBlock.exists_character b hb
  have hχc : Continuous χ := (b.smooth χ hχK.1).continuous
  let m : Fˣ →* ℂ :=
    { toFun := fun x => χ (GeneralLinear.scalar x)
      map_one' := by simp only [map_one, hχ1]
      map_mul' := fun x y => by simp only [map_mul]; exact hχmul _ _ }
  let η₀ : Fˣ →* ℂˣ := m.toHomUnits
  have hcont : Continuous η₀ := by
    refine Units.continuous_iff.mpr ⟨hχc.comp GLOneBlock.continuous_scalar, ?_⟩
    have hinv : ∀ x, (((η₀ x)⁻¹ : ℂˣ) : ℂ) = χ (GeneralLinear.scalar x⁻¹) := fun x => by
      rw [← map_inv]
      rfl
    simp_rw [hinv]
    exact (hχc.comp GLOneBlock.continuous_scalar).comp continuous_inv
  have hval : ∀ g, ((η₀ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) = χ g := fun g => by
    change χ (GeneralLinear.scalar (Matrix.GeneralLinearGroup.det g)) = χ g
    rw [GLOneBlock.scalar_det]
  refine ⟨⟨η₀, hcont⟩, ?_, fun v g => ?_⟩
  · change (fun g => ((η₀ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ)) ∈ b.space
    simp_rw [hval]
    exact hχK.1
  · change v.val g = ((η₀ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) * v.val 1
    obtain ⟨c, hc⟩ := hχspan v.val v.2
    rw [hval, hc]
    simp [hχ1, mul_comm]

/-- An irreducible admissible block of `GL_1(ℝ)` is given by the character of some
`RealCharacterData`. -/
theorem exists_realCharacterData_of_block (b : Block ℝ 1) (hb : b.IsIrreducibleAdmissible) :
    ∃ d : RealCharacterData,
      (fun g => (d.character (Matrix.GeneralLinearGroup.det g) : ℂ)) ∈ b.space ∧
      ∀ (v : b.KFinite) g, v.val g = (d.character (Matrix.GeneralLinearGroup.det g) : ℂ) * v.val 1 := by
  obtain ⟨η, hmem, hη⟩ := GLOneBlock.exists_continuousCharacter b hb
  obtain ⟨p, c, hc⟩ := exists_realCharacterParameters η
  exact ⟨⟨η, p, c, hc⟩, hmem, hη⟩

/-- An irreducible admissible block of `GL_1(ℂ)` is given by the character of some
`ComplexCharacterData`. -/
theorem exists_complexCharacterData_of_block (b : Block ℂ 1) (hb : b.IsIrreducibleAdmissible) :
    ∃ d : ComplexCharacterData,
      (fun g => (d.character (Matrix.GeneralLinearGroup.det g) : ℂ)) ∈ b.space ∧
      ∀ (v : b.KFinite) g, v.val g = (d.character (Matrix.GeneralLinearGroup.det g) : ℂ) * v.val 1 := by
  obtain ⟨η, hmem, hη⟩ := GLOneBlock.exists_continuousCharacter b hb
  obtain ⟨k, c, hc⟩ := exists_complexCharacterParameters η
  exact ⟨⟨η, k, c, hc⟩, hmem, hη⟩

/-! ### Presentations for simple transpositions -/

/-- **Simple transpositions over `ℝ`.** -/
theorem principalSeriesSimplePresentation_real : PrincipalSeriesSimplePresentationFor ℝ := by
  intro μ N B hB π hπ i j hij
  cases B with
  | mk len size pos sum =>
    have hsize : size = fun _ => 1 := funext hB
    subst hsize
    have hN : len = N := by simpa using sum
    subst hN
    choose d hdmem hd using fun a => exists_realCharacterData_of_block (π a) (hπ a)
    exact exists_real_adjacentPresentation (n := len) (i := i) (j := j) hij.symm d hd hdmem μ

/-- **Simple transpositions over `ℂ`.** -/
theorem principalSeriesSimplePresentation_complex : PrincipalSeriesSimplePresentationFor ℂ := by
  intro μ N B hB π hπ i j hij
  cases B with
  | mk len size pos sum =>
    have hsize : size = fun _ => 1 := funext hB
    subst hsize
    have hN : len = N := by simpa using sum
    subst hN
    choose d hdmem hd using fun a => exists_complexCharacterData_of_block (π a) (hπ a)
    exact exists_complex_adjacentPresentation (n := len) (i := i) (j := j) hij.symm d hd hdmem μ

/-- The reduction for simple transpositions holds; its hypotheses are not needed. -/
theorem principalSeriesSimplePresentationReduction : PrincipalSeriesSimplePresentationReduction :=
  ⟨fun _ => principalSeriesSimplePresentation_real,
    fun _ => principalSeriesSimplePresentation_complex⟩

end Langlands.NormalizedIntertwining.Archimedean
