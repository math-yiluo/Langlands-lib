import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexLeviAssembly
import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointParameter
import Langlands.LocalFactor.ArchimedeanGamma
import Mathlib.Analysis.Complex.Circle

/-! # Complex classical parameters in the adjoint matrix model

The standard diagonal representative gives a split cocycle in the dual Levi.
Unitary data give compact closure in the general linear group. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC ClassicalForm Langlands.Weil.Archimedean ClassicalTits
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix

variable {n : ℕ}

section Compact

/-- The unitary diagonal torus of the general linear group. -/
def circleDiagonal (n : ℕ) : (Fin n → Circle) →* GeneralLinear n ℂ :=
  (glDiagonal n).comp (MonoidHom.pi fun i => Circle.toUnits.comp (Pi.evalMonoidHom _ i))

theorem continuous_circleDiagonal (n : ℕ) : Continuous (circleDiagonal n) := by
  have hc : Continuous fun x : Fin n → Circle => (circleDiagonal n x).val := by
    change Continuous fun x : Fin n → Circle => Matrix.diagonal fun i => (x i : ℂ)
    exact Continuous.matrix_diagonal (continuous_pi fun i => continuous_subtype_val.comp
      (continuous_apply i))
  refine Units.continuous_iff.mpr ⟨hc, ?_⟩
  change Continuous fun x => ((circleDiagonal n x)⁻¹).val
  simp only [← map_inv]
  exact hc.comp continuous_inv

theorem isCompact_closure_glParameter {χ : TorusCharacter n} (hχ : IsUnitary χ) :
    IsCompact (closure (Set.range (glParameter χ))) := by
  have hc := isCompact_range (continuous_circleDiagonal n)
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rintro _ ⟨z, rfl⟩
  let x : Fin n → Circle := fun i => ⟨((χ i z : ℂˣ) : ℂ), by
    change ((χ i z : ℂˣ) : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, hχ]⟩
  refine ⟨x, Units.ext ?_⟩
  rfl

end Compact

section Standard

variable (b : Family)

/-- Weights of the standard representation in the split basis, in matrix order. -/
def standardCharacters (χ : TorusCharacter n) : TorusCharacter (size b n) := fun x =>
  if h : x.val < n then χ ⟨x.val, h⟩
  else if h' : x.rev.val < n then (χ ⟨x.rev.val, h'⟩)⁻¹ else 1

/-- Character data for the ordered sum of characters in the standard representation. -/
def standardData (d : Fin n → ComplexCharacterData) : Fin (size b n) → ComplexCharacterData :=
  fun x => if h : x.val < n then d ⟨x.val, h⟩
    else if h' : x.rev.val < n then (d ⟨x.rev.val, h'⟩).inverse else ComplexCharacterData.trivial

theorem dataCharacter_standardData (d : Fin n → ComplexCharacterData) :
    dataCharacter (standardData b d) = standardCharacters b (dataCharacter d) := by
  funext x
  simp only [dataCharacter, standardData, standardCharacters]
  split_ifs <;> rfl

theorem standardCharacters_apply (χ : TorusCharacter n) (x : Index b n) (z : ComplexWeil) :
    standardCharacters b χ x z = weight b x (torusValue χ z) := by
  unfold standardCharacters weight
  split_ifs <;> rfl

theorem IsUnitary.standardCharacters {χ : TorusCharacter n} (hχ : IsUnitary χ) :
    IsUnitary (ComplexClassical.standardCharacters b χ) := by
  intro x z
  rw [standardCharacters_apply]
  rcases coord_cases b x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h, h'⟩
  · rw [weight_row_eq, torusValue_apply, hχ]
  · rw [weight_rev_row, torusValue_apply, Units.val_inv_eq_inv_val, norm_inv, hχ, inv_one]
  · rw [weight_middle b _ h h', Units.val_one, norm_one]

theorem glParameter_standardCharacters (χ : TorusCharacter n) (z : ComplexWeil) :
    glParameter (standardCharacters b χ) z = diagonal b (torusValue χ z) := by
  apply Units.ext
  rw [coe_glParameter]
  simp only [standardCharacters_apply]
  rfl

theorem det_standardCharacters (χ : TorusCharacter n) (z : ComplexWeil) :
    (glParameter (standardCharacters b χ) z).val.det = 1 := by
  rw [glParameter_standardCharacters]
  change (Matrix.diagonal fun x => (weight b x (torusValue χ z) : ℂ)).det = 1
  rw [Matrix.det_diagonal]
  refine Finset.prod_involution (fun x _ => x.rev) (fun x _ => ?_) (fun x _ h => ?_)
    (fun x _ => Finset.mem_univ _) (fun x _ => Fin.rev_rev x)
  · rw [weight_rev, Units.mul_inv]
  · intro he
    have h₁ : ¬ x.val < n := by
      have h₂ := two_mul_le_size b n
      have h₃ := congrArg Fin.val he
      rw [Fin.val_rev] at h₃
      omega
    exact h (by rw [weight_middle b _ h₁ (by rwa [he]), Units.val_one])

theorem rev_standardCharacters (χ : TorusCharacter n) (x : Index b n) (z : ComplexWeil) :
    standardCharacters b χ x.rev z = (standardCharacters b χ x z)⁻¹ := by
  rw [standardCharacters_apply, standardCharacters_apply, weight_rev]

end Standard

section Adjoint

variable {k : Kind} (L : Levi k n)

theorem mem_adjoint_group (χ : TorusCharacter (ClassicalAdjoint.size k n)) (z : ComplexWeil)
    (hrev : ∀ i, χ i.rev z = (χ i z)⁻¹) (hd : (glParameter χ z).val.det = 1) :
    glParameter χ z ∈ ClassicalAdjoint.group k n := by
  intro _
  refine ⟨?_, hd⟩
  rw [coe_glParameter, Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, ClassicalAdjoint.gram, Matrix.of_apply]
  by_cases h : j = i.rev
  · subst j
    rw [ite_eq_left rfl, hrev, mul_right_comm, Units.mul_inv, one_mul]
  · rw [ite_eq_right h, mul_zero, zero_mul]

/-- A diagonal complex Weil homomorphism in the split adjoint parameter interface.
The diagonal commutes with the split centre of every standard Levi. -/
def adjointDiagonal (χ : TorusCharacter (ClassicalAdjoint.size k n))
    (h : ∀ z, glParameter χ z ∈ ClassicalAdjoint.group k n) :
    ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ) where
  toFun := glParameter χ
  continuous := continuous_glParameter χ
  dual := h
  levi z i j hij := by
    by_cases he : i = j
    · subst j
      rfl
    · exact (hij (by rw [coe_glParameter, Matrix.diagonal_apply_ne _ he])).elim
  cocycle g h := by
    rw [map_mul, Units.val_mul, ite_eq_left (show (1 : ComplexWeil →ₜ* ℂˣ) g = 1 from rfl)]

theorem adjointDiagonal_bounded {χ : TorusCharacter (ClassicalAdjoint.size k n)}
    (h : ∀ z, glParameter χ z ∈ ClassicalAdjoint.group k n) (hχ : IsUnitary χ) :
    (adjointDiagonal L χ h).Bounded := isCompact_closure_glParameter hχ

end Adjoint

universe w

section SymplecticModel

variable (L : Levi .symplectic n)

/-- Split adjoint parameter of the symplectic group in the standard basis. -/
def symplecticAdjoint (χ : TorusCharacter n) :
    ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ) :=
  adjointDiagonal L (standardCharacters .oddSO χ) fun z =>
    mem_adjoint_group (k := .symplectic) (n := n) _ z
      (fun i => rev_standardCharacters .oddSO χ i z) (det_standardCharacters .oddSO χ z)

theorem symplecticAdjoint_apply (χ : TorusCharacter n) (z : ComplexWeil) :
    (symplecticAdjoint L χ).toFun z = (dualParameter .sp χ z).val :=
  glParameter_standardCharacters .oddSO χ z

theorem symplecticAdjoint_bounded {χ : TorusCharacter n} (hχ : IsUnitary χ) :
    (symplecticAdjoint L χ).Bounded := isCompact_closure_glParameter (hχ.standardCharacters .oddSO)

theorem symplecticAdjoint_of_parameter {π : Langlands.RealReductive.HilbertRepresentation.{0,w} (points .sp n ℂ)}
    {φ : ComplexWeil →* points .oddSO n ℂ} (h : IsBCParameter .sp π φ) :
    ∃ d : Fin n → ComplexCharacterData, IsUnitary (dataCharacter d) ∧
      IsUnitaryEquivalent π (bcPrincipalSeries .sp d) ∧
      (symplecticAdjoint L (dataCharacter d)).Bounded ∧
      ∃ g ∈ points .oddSO n ℂ, ∀ z,
        (φ z : GeneralLinear (size .oddSO n) ℂ) = g *
          (show GeneralLinear (size .oddSO n) ℂ from (symplecticAdjoint L (dataCharacter d)).toFun z) * g⁻¹ := by
  obtain ⟨d, hd, he, g, hg, hc⟩ := h
  exact ⟨d, hd, he, symplecticAdjoint_bounded L hd, g, hg, fun z => by
    rw [symplecticAdjoint_apply]
    exact hc z⟩

end SymplecticModel

section OddModel

variable (L : Levi .odd n)

/-- Split adjoint parameter of the odd special orthogonal group in the standard basis. -/
def oddAdjoint (χ : TorusCharacter n) :
    ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ) :=
  adjointDiagonal L (standardCharacters .sp χ) fun z =>
    mem_adjoint_group (k := .odd) (n := n) _ z
      (fun i => rev_standardCharacters .sp χ i z) (det_standardCharacters .sp χ z)

theorem oddAdjoint_apply (χ : TorusCharacter n) (z : ComplexWeil) :
    (oddAdjoint L χ).toFun z = (dualParameter .oddSO χ z).val :=
  glParameter_standardCharacters .sp χ z

theorem oddAdjoint_bounded {χ : TorusCharacter n} (hχ : IsUnitary χ) :
    (oddAdjoint L χ).Bounded := isCompact_closure_glParameter (hχ.standardCharacters .sp)

theorem oddAdjoint_of_parameter {π : Langlands.RealReductive.HilbertRepresentation.{0,w} (points .oddSO n ℂ)}
    {φ : ComplexWeil →* points .sp n ℂ} (h : IsBCParameter .oddSO π φ) :
    ∃ d : Fin n → ComplexCharacterData, IsUnitary (dataCharacter d) ∧
      IsUnitaryEquivalent π (bcPrincipalSeries .oddSO d) ∧
      (oddAdjoint L (dataCharacter d)).Bounded ∧
      ∃ g ∈ points .sp n ℂ, ∀ z,
        (φ z : GeneralLinear (size .sp n) ℂ) = g *
          (show GeneralLinear (size .sp n) ℂ from (oddAdjoint L (dataCharacter d)).toFun z) * g⁻¹ := by
  obtain ⟨d, hd, he, g, hg, hc⟩ := h
  exact ⟨d, hd, he, oddAdjoint_bounded L hd, g, hg, fun z => by
    rw [oddAdjoint_apply]
    exact hc z⟩

end OddModel

section EvenModel

variable {m : ℕ} (L : Levi .even (m + 1))

/-- Split adjoint parameter of the even special orthogonal group in the standard basis. -/
def evenAdjoint (χ : TorusCharacter (m + 1)) :
    ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ) :=
  adjointDiagonal L (standardCharacters .sp χ) fun z =>
    mem_adjoint_group (k := .even) (n := (m + 1)) _ z
      (fun i => rev_standardCharacters .sp χ i z) (det_standardCharacters .sp χ z)

theorem evenAdjoint_apply (χ : TorusCharacter (m + 1)) (z : ComplexWeil) :
    (evenAdjoint L χ).toFun z = (evenParameter m χ z : GeneralLinear (size .sp (m + 1)) ℂ) :=
  glParameter_standardCharacters .sp χ z

theorem evenAdjoint_bounded {χ : TorusCharacter (m + 1)} (hχ : IsUnitary χ) :
    (evenAdjoint L χ).Bounded := isCompact_closure_glParameter (hχ.standardCharacters .sp)

theorem evenAdjoint_of_parameter {π : Langlands.RealReductive.HilbertRepresentation.{0,w} (evenSO m true ℂ)}
    {φ : ComplexWeil →* evenSO m true ℂ} (h : IsEvenParameter m π φ) :
    ∃ d : Fin (m + 1) → ComplexCharacterData, IsUnitary (dataCharacter d) ∧
      IsUnitaryEquivalent π (evenPrincipalSeries m d) ∧
      (evenAdjoint L (dataCharacter d)).Bounded ∧
      ∃ g ∈ evenSO m true ℂ, ∀ z,
        (φ z : GeneralLinear (size .sp (m + 1)) ℂ) = g *
          (show GeneralLinear (size .sp (m + 1)) ℂ from (evenAdjoint L (dataCharacter d)).toFun z) * g⁻¹ := by
  obtain ⟨d, hd, he, g, hg, hc⟩ := h
  exact ⟨d, hd, he, evenAdjoint_bounded L hd, g, hg, fun z => by
    rw [evenAdjoint_apply]
    exact hc z⟩

end EvenModel

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
