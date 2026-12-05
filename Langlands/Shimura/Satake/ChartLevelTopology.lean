import Langlands.Shimura.Unitary.KottwitzPrincipalSeries

/-! # Openness of the level of an unramified chart -/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura.KottwitzUnramified.Satake

open Global.AdelicFunctoriality

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

omit [IsScalarTower E K A] in
private theorem continuous_chartMatrix (c : UnramifiedChart σ p n) :
    letI : TopologicalSpace (p.adicCompletion ℚ ⊗[ℚ] A) := moduleTopology (p.adicCompletion ℚ) _
    Continuous (chartEquiv c.charts) := by
  let : TopologicalSpace (p.adicCompletion ℚ ⊗[ℚ] A) := moduleTopology (p.adicCompletion ℚ) _
  have : IsModuleTopology (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A) := ⟨rfl⟩
  refine IsModuleTopology.continuous_of_ringHom (R := p.adicCompletion ℚ)
    (chartEquiv c.charts).toRingHom (continuous_pi fun q => ?_)
  refine (Continuous.matrix_diagonal (continuous_pi fun _ =>
    FiniteExtension.continuous_completionMap p q.1)).congr fun s => ?_
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [chartEquiv_algebraMap, Matrix.algebraMap_eq_diagonal]
  rfl

omit [IsTotallyComplex K] in
private theorem isOpen_integralMatrices :
    IsOpen (integralMatrices K p n : Set (MatrixProduct K p n)) := by
  change IsOpen {X : MatrixProduct K p n | ∀ q i j, X q i j ∈ q.1.adicCompletionIntegers K}
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun q => isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => (Valued.isOpen_valuationSubring _).preimage
      ((continuous_apply j).comp ((continuous_apply i).comp (continuous_apply q)))

/-- In the canonical local topology, integrality of a point and its inverse is an open
condition. -/
theorem chartLevel_isOpen (c : UnramifiedChart σ p n) :
    IsOpen (c.level : Set (LocalPoints σ p)) := by
  let : TopologicalSpace (p.adicCompletion ℚ ⊗[ℚ] A) := moduleTopology (p.adicCompletion ℚ) _
  have hfst : Continuous (fun g : LocalPoints σ p =>
      (g.1.1 : (p.adicCompletion ℚ ⊗[ℚ] A)ˣ)) :=
    continuous_fst.comp continuous_subtype_val
  have hval : Continuous (fun g : LocalPoints σ p => (pointUnit c.charts g : MatrixProduct K p n)) :=
    (continuous_chartMatrix c).comp (Units.continuous_val.comp hfst)
  have hinv : Continuous (fun g : LocalPoints σ p =>
      ((pointUnit c.charts g)⁻¹ : (MatrixProduct K p n)ˣ).val) :=
    (continuous_chartMatrix c).comp (Units.continuous_coe_inv.comp hfst)
  exact (isOpen_integralMatrices.preimage hval).inter (isOpen_integralMatrices.preimage hinv)

/-- The chart level as an open subgroup of the local points. -/
def chartOpenLevel (c : UnramifiedChart σ p n) : OpenSubgroup (LocalPoints σ p) :=
  ⟨c.level, chartLevel_isOpen c⟩

end Langlands.Shimura.KottwitzUnramified.Satake
