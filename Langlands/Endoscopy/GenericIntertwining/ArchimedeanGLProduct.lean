import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexLeviAssembly
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealGLWeil

/-! # Tempered inducing data for Levi subgroups with only GL factors -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive HilbertRepresentation MeasureTheory
open Langlands.Weil.Archimedean Langlands.Endoscopy.Parameter ArchimedeanGLFactor
open ComplexClassical
open scoped _root_.Matrix

universe w

variable {ι : Type} [Fintype ι] {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    {A : Type} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] (R : RealReductiveGroup A M)
    {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

/-- Completed tensor factorization in a product chart with no residual coordinates. -/
def IsProductModel (e : (∀ i, G i) ≃ₜ* M) (π : HilbertRepresentation.{0,w} M)
    (τ : ∀ i, HilbertRepresentation.{0,w} (G i)) : Prop :=
  IsTensorProduct (π.restrictHom e.toMonoidHom e.continuous) τ

theorem exists_temperedProductModel [∀ i, IsTopologicalGroup (G i)]
    {B : ι → Type} [∀ i, Ring (B i)] [∀ i, Algebra ℝ (B i)]
    [∀ i, FiniteDimensional ℝ (B i)] [∀ i, TopologicalSpace (B i)]
    [∀ i, IsModuleTopology ℝ (B i)] (S : ∀ i, RealReductiveGroup (B i) (G i))
    (e : (∀ i, G i) ≃ₜ* M)
    (hK : ∀ g ∈ R.maximalCompact, ∀ i, e.symm g i ∈ (S i).maximalCompact)
    (π : HilbertRepresentation.{0,w} M) (hu : π.IsUnitary) (hi : π.IsIrreducible)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup)
    [μ.IsHaarMeasure] (ht : IsTempered R π μ) :
    ∃ τ : ∀ i, HilbertRepresentation.{0,w} (G i),
      IsProductModel e π τ ∧ ∀ i, IsIrreducibleUnitaryTempered (S i) (τ i) := by
  classical
  have : Nontrivial π.Space := hi.1
  have hi' : (π.restrictHom e.toMonoidHom e.continuous).IsIrreducible := by
    refine ⟨hi.1, fun W hW hinv => hi.2 W hW fun g v hv => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective g
    exact hinv x v hv
  obtain ⟨τ, hτu, hτi, hτ⟩ := exists_isTensorProduct_of_realReductive S
    (π.restrictHom e.toMonoidHom e.continuous) (fun x => hu (e x)) hi'
  refine ⟨τ, hτ, fun i => ⟨hτu i, hτi i, ?_⟩⟩
  intro _ _ ν hν
  obtain ⟨T⟩ := hτ
  refine isTempered_factor_of_tensorRealization R i (S i) e.toMonoidHom e.continuous
    e.symm.toMonoidHom e.symm.continuous e.apply_symm_apply e.symm_apply_apply
    (π := π) (τ := τ) T (fun j => (S j).maximalCompact) hK le_rfl ?_ μ ht ν
  intro j _
  have : Nontrivial (τ j).Space := (hτi j).1
  exact exists_ne_zero_mem_kFiniteVectors (S j) (τ j)

variable {n : ι → ℕ}

/-- A matrix parameter for each real general linear factor in a tensor realization. -/
def IsRealProductParameter (e : (∀ i, GL (Fin (n i)) ℝ) ≃ₜ* M)
    (π : HilbertRepresentation.{0,w} M) (φ : ∀ i, LRep .archimedean RealWeil (n i)) : Prop :=
  ∃ τ, IsProductModel e π τ ∧ ∀ i, IsIrreducibleUnitaryTempered (glReal (n i)) (τ i) ∧
    IsRealMatrixParameter (τ i) (φ i)

/-- A diagonal Weil parameter for each complex general linear factor. -/
def IsComplexProductParameter (e : (∀ i, GL (Fin (n i)) ℂ) ≃ₜ* M)
    (π : HilbertRepresentation.{0,w} M) (χ : ∀ i, TorusCharacter (n i)) : Prop :=
  ∃ τ, IsProductModel e π τ ∧ ∀ i, IsIrreducibleUnitaryTempered (glComplex (n i)) (τ i) ∧
    IsGLCharacterParameter (τ i) (χ i)

theorem exists_realProductParameter (hGL : TemperedGLParameterStatement.{w})
    (e : (∀ i, GL (Fin (n i)) ℝ) ≃ₜ* M)
    (hK : ∀ g ∈ R.maximalCompact, ∀ i, e.symm g i ∈ (glReal (n i)).maximalCompact)
    (π : HilbertRepresentation.{0,w} M) (hu : π.IsUnitary) (hi : π.IsIrreducible)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup)
    [μ.IsHaarMeasure] (ht : IsTempered R π μ) :
    ∃ φ, IsRealProductParameter e π φ := by
  obtain ⟨τ, hτ, h⟩ := exists_temperedProductModel R (fun i => glReal (n i)) e hK π hu hi μ ht
  have hh (i : ι) : ∃ φ, IsRealMatrixParameter (τ i) φ := by
    let : MeasurableSpace (glReal (n i)).zeroGroup := borel _
    have : BorelSpace (glReal (n i)).zeroGroup := ⟨rfl⟩
    have := (glReal (n i)).locallyCompactSpace_zeroGroup
    exact exists_realMatrixParameter (hGL.1 _ (τ i) (h i).1 (h i).2.1
      Measure.haar inferInstance ((h i).2.2 Measure.haar inferInstance))
  choose φ hφ using hh
  exact ⟨φ, τ, hτ, fun i => ⟨h i, hφ i⟩⟩

theorem exists_complexProductParameter (hGL : TemperedGLParameterStatement.{w})
    (e : (∀ i, GL (Fin (n i)) ℂ) ≃ₜ* M)
    (hK : ∀ g ∈ R.maximalCompact, ∀ i, e.symm g i ∈ (glComplex (n i)).maximalCompact)
    (π : HilbertRepresentation.{0,w} M) (hu : π.IsUnitary) (hi : π.IsIrreducible)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup)
    [μ.IsHaarMeasure] (ht : IsTempered R π μ) :
    ∃ χ, IsComplexProductParameter e π χ := by
  obtain ⟨τ, hτ, h⟩ := exists_temperedProductModel R (fun i => glComplex (n i)) e hK π hu hi μ ht
  have hh (i : ι) : ∃ χ, IsGLCharacterParameter (τ i) χ := by
    let : MeasurableSpace (glComplex (n i)).zeroGroup := borel _
    have : BorelSpace (glComplex (n i)).zeroGroup := ⟨rfl⟩
    have := (glComplex (n i)).locallyCompactSpace_zeroGroup
    exact exists_glCharacterParameter (hGL.2 _ (τ i) (h i).1 (h i).2.1
      Measure.haar inferInstance ((h i).2.2 Measure.haar inferInstance))
  choose χ hχ using hh
  exact ⟨χ, τ, hτ, fun i => ⟨h i, hχ i⟩⟩

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
