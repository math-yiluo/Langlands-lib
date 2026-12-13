import Langlands.Algebra.BaseChangeCentralizerUnits
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.BaseChange.GeneralLinearConjugationInduction
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.BaseChange.TwistedCharacter.CyclicFixedAlgebraTori
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Mathlib.FieldTheory.Separable

/-! # Two-sided Haar measures on semisimple general linear centralizers -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure QuotientIntegration _root_.Topology
open CentralSimple (elementCentralizerUnits elementCentralizerUnits_val)
open scoped _root_.Topology

attribute [local instance] glMeasurableSpace glBorelSpace LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

private def centralizerUnitsContinuousMulEquiv (x : GeneralLinear n F) :
    (Subalgebra.centralizer F {x.val})ˣ ≃ₜ* glCentralizer x := by
  let A := Subalgebra.centralizer F {x.val}
  let e : Aˣ ≃* glCentralizer x := (elementCentralizerUnits (F := F) x).trans
    (MulEquiv.subgroupCongr (glCentralizer_eq_centralizer x).symm)
  have heq : Subtype.val ∘ e = Units.map A.val.toMonoidHom :=
    funext fun a => elementCentralizerUnits_val x a
  have hmap : IsEmbedding (Units.map A.val.toMonoidHom) := IsEmbedding.subtypeVal.units_map
  have he : IsEmbedding e := IsEmbedding.subtypeVal.of_comp_iff.mp (by rwa [heq])
  let hom := e.toEquiv.toHomeomorphOfIsInducing he.isInducing
  exact { e with continuous_toFun := hom.continuous, continuous_invFun := hom.symm.continuous }

/-- An algebra decomposition of the matrix commutant into split matrix factors induces
an isomorphism of the general linear centralizer with the product of their unit groups. -/
def glCentralizerMatrixProductEquiv (x : GeneralLinear n F)
    {ι : Type v} [Fintype ι] {L : ι → Type w} [∀ i, Field (L i)]
    [∀ i, Algebra F (L i)] [∀ i, TopologicalSpace (L i)] [∀ i, IsModuleTopology F (L i)]
    {d : ι → ℕ} (e : Subalgebra.centralizer F {x.val} ≃ₐ[F] Langlands.Algebra.MatrixProduct L d) :
    glCentralizer x ≃ₜ* (∀ i, GeneralLinear (d i) (L i)) := by
  let A := Subalgebra.centralizer F {x.val}
  let B := Langlands.Algebra.MatrixProduct L d
  let : IsModuleTopology F (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  let : IsModuleTopology F A := HarmonicAnalysis.isModuleTopology_submodule A.toSubmodule
  let : IsModuleTopology F B := inferInstanceAs (IsModuleTopology F (∀ i, Fin (d i) → Fin (d i) → L i))
  let f : A ≃ₜ* B :=
    { e.toMulEquiv with
      continuous_toFun := HarmonicAnalysis.continuous_of_linearMap' e.toLinearMap
      continuous_invFun := HarmonicAnalysis.continuous_of_linearMap' e.symm.toLinearMap }
  exact (centralizerUnitsContinuousMulEquiv x).symm.trans
    ((Units.mapContinuousMulEquiv f).trans ContinuousMulEquiv.piUnits)

/-- A semisimple general linear centralizer has a two-sided Haar measure. -/
theorem exists_twoSidedHaar_glCentralizer_of_semisimple (x : GeneralLinear n F)
    (hx : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' x.val)) :
    ∃ μ : Measure (glCentralizer x), μ.IsHaarMeasure ∧ μ.IsMulRightInvariant := by
  classical
  obtain ⟨ι, _, _, L, d, _, _, _, _, _, hL, hLocal, -, ⟨e⟩⟩ :=
    exists_centralizer_matrixProduct x.val hx
  let : ∀ i, IsModuleTopology F (L i) := hL
  let : ∀ i, IsNonarchimedeanLocalField (L i) := hLocal
  let φ := glCentralizerMatrixProductEquiv x e
  let μ (i : ι) : Measure (GeneralLinear (d i) (L i)) := Measure.haar
  let : ∀ i, (μ i).IsHaarMeasure := fun _ => inferInstance
  let : ∀ i, (μ i).InnerRegular := fun i => by
    let : (μ i).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (μ i)
    exact inferInstance
  let : ∀ i, (μ i).IsMulRightInvariant := fun i =>
    generalLinear_haar_rightInvariant (L i) (d i) (μ i)
  exact ⟨(Measure.pi μ).map φ.symm, φ.symm.isHaarMeasure_map _, isMulRightInvariant_map φ.symm _⟩

/-- A finite-order matrix with an order exponent nonzero in the field has a
semisimple action on column vectors and hence a two-sided Haar centralizer. -/
theorem exists_twoSidedHaar_glCentralizer_of_pow_eq_one (x : GeneralLinear n F) {m : ℕ}
    (hm : (m : F) ≠ 0) (hx : x ^ m = 1) :
    ∃ μ : Measure (glCentralizer x), μ.IsHaarMeasure ∧ μ.IsMulRightInvariant := by
  apply exists_twoSidedHaar_glCentralizer_of_semisimple x
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C 1 hm one_ne_zero).squarefree
  rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, map_one, ← map_pow]
  have hx' : x.val ^ m = (1 : Matrix (Fin n) (Fin n) F) := by
    rw [← Units.val_pow_eq_pow_val, hx]
    rfl
  rw [hx', map_one, sub_self]

end Langlands.BaseChange
