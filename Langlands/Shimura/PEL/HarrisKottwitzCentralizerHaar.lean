import Langlands.Shimura.PEL.HarrisKottwitzCentralizerLie
import Langlands.Shimura.PEL.HarrisKottwitzTraceHaarTransport
import Langlands.Analysis.Local.QuotientMeasureExistence
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The real centralizer Haar measures in the Harris normalization -/

noncomputable section

open NumberField Algebra MeasureTheory MeasureTheory.Measure
open Langlands.LinearLieGroup Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "s" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
local notation "J" γ:max => (normOneSubgroupMatrixUnit D C (sliceCentralizer D γ)).range
local notation "L" γ:max => sliceCentralizerMatrixLie D C γ
local notation "V" γ:max => skewCommutant s (pointMatrices D C γ)

/-- In the matrix realization, forgetting the zero infinitesimal multiplier
identifies the Lie algebra with the skew-adjoint matrix commutant. -/
def sliceCentralizerLieEquiv (γ : G) : L γ ≃ₗ[ℝ] V γ where
  toFun X := ⟨X.val.1, ((mem_sliceCentralizerMatrixLie_iff D C γ X.val).mp X.property).2⟩
  invFun Y := ⟨(Y.val, 0), (mem_sliceCentralizerMatrixLie_iff D C γ _).mpr ⟨rfl, Y.property⟩⟩
  left_inv X := Subtype.ext (Prod.ext rfl
    ((mem_sliceCentralizerMatrixLie_iff D C γ X.val).mp X.property).1.symm)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- A semisimple real slice centralizer admits two-sided Haar with trace
density at scale one. -/
theorem exists_normalized_sliceCentralizerHaar (γ : G) (hγ : IsSemisimple D C γ) :
    ∃ η : Measure (sliceCentralizer D γ), IsHaarMeasure η ∧ IsMulRightInvariant η ∧
      HasTraceDensity η (fun g => pointMatrices D C g.val.val) (V γ) 1 := by
  letI : Module.Finite ℚ A := D.finite_rat
  let hJ := isClosed_sliceCentralizer D γ
  let φ := normOneSubgroupMatrixEquiv D C (sliceCentralizer D γ) hJ
  let h := normOneSubgroupMatrix_isExpLieAlgebra D C (sliceCentralizer D γ) hJ
  let f := AlgHom.fst ℝ M ℝ
  let e := sliceCentralizerLieEquiv D C γ
  let g : Mˣ := (MulEquiv.prodUnits (realPointMatrixUnit D C γ)).1
  have hg : g.val = pointMatrices D C γ := rfl
  have hB : ((productMatrixTraceForm (I := E →+* ℝ) (n := n)).restrict (V γ)).Nondegenerate := by
    rw [← hg]
    exact productMatrixTraceForm_nondegenerate_skewCommutant
      (fun τ => if τ = C.distinguished then n - 1 else n) g (multiplier σ γ) hγ
      (pointMatrices_similitude D C γ)
  have hf : Function.Injective (fun x : J γ => f (x.val : M × ℝ)) := by
    intro x y he
    obtain ⟨a, rfl⟩ := φ.surjective x
    obtain ⟨b, rfl⟩ := φ.surjective y
    change pointMatrices D C a.val.val = pointMatrices D C b.val.val at he
    exact congrArg φ (Subtype.ext (Subtype.ext (pointMatrices_injective D C he)))
  exact exists_normalized_traceHaar_borel h φ f e hf (fun _ => rfl) hB

private theorem isSemisimple_one : IsSemisimple D C (1 : G) := by
  intro τ
  have h : pointMatrices D C (1 : G) = 1 := (D.realMatrixEquiv C).map_one
  rw [h, Pi.one_apply]
  change Module.End.IsSemisimple ((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _) 1)
  rw [map_one]
  exact Module.End.isSemisimple_id

include C in
/-- The actual norm-one section is unimodular. Its full group is the
centralizer of the identity, so the trace form also gives a two-sided
Haar measure on the section. -/
theorem isMulRightInvariant_normOne (μ : Measure G₁) [IsHaarMeasure μ] :
    IsMulRightInvariant μ := by
  letI : Module.Finite ℚ A := D.finite_rat
  letI : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  letI : T2Space G₁ := t2Space_normOne σ
  letI : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let H := sliceCentralizer D (1 : G)
  let φ : H ≃ₜ* G₁ :=
    { toFun := fun x => x.val
      invFun := fun x => ⟨x, (mem_sliceCentralizer_iff_commute D).mpr (Commute.one_right x.val)⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  obtain ⟨η, hη, hr, _⟩ := exists_normalized_sliceCentralizerHaar D C 1
    (isSemisimple_one D C)
  letI : IsHaarMeasure η := hη
  letI : IsMulRightInvariant η := hr
  let η' := η.map φ
  letI : IsHaarMeasure η' := φ.isHaarMeasure_map η
  letI : IsMulRightInvariant η' := isMulRightInvariant_map φ η
  rw [isMulLeftInvariant_eq_smul μ η']
  infer_instance

variable [Module.Finite ℚ A]

/-- With any ambient Haar measure, a semisimple point has orbital measures
with the prescribed common trace scale one. -/
theorem nonempty_normalized_orbitalMeasures (μ : Measure G₁) [IsHaarMeasure μ]
    (γ : G) (hγ : IsSemisimple D C γ) :
    Nonempty (OrbitalMeasures D C μ γ 1) := by
  letI : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  letI : T2Space G₁ := t2Space_normOne σ
  letI : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  letI : LocallyCompactSpace (sliceCentralizer D γ) := (isClosed_sliceCentralizer D γ).locallyCompactSpace
  letI : IsMulRightInvariant μ := isMulRightInvariant_normOne D C μ
  letI : μ.Regular := regular_of_haar_secondCountable μ
  obtain ⟨η, hη, hr, hd⟩ := exists_normalized_sliceCentralizerHaar D C γ hγ
  letI : IsHaarMeasure η := hη
  letI : IsMulRightInvariant η := hr
  letI : SecondCountableTopology (sliceCentralizer D γ) :=
    TopologicalSpace.Subtype.secondCountableTopology (sliceCentralizer D γ : Set G₁)
  letI : η.Regular := regular_of_haar_secondCountable η
  obtain ⟨ν, hν⟩ :=
    compatibleMeasureExists (sliceCentralizer D γ) (isClosed_sliceCentralizer D γ) μ η
  exact ⟨{
    centralizer := η
    haar := hη
    rightInvariant := hr
    normalizedDensity := hd
    quotient := ν
    compatible := hν }⟩

end Langlands.Shimura.KottwitzReal
