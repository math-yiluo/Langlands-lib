import Langlands.Algebra.ReducedNormFiniteChart
import Langlands.Automorphic.SplitSimpleAlgebraGammaExists
import Langlands.LocalField.PadicResidueNormalization
import Langlands.Representation.GodementJacquet.SimpleAlgebra.SimpleZetaUnitHaar
import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaData

/-! # Existence of direct and dual local zeta continuations in a split algebra -/

noncomputable section

open MeasureTheory
open scoped Matrix NNReal TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionHeckeClass.SplitGamma

open Langlands.CentralSimple Langlands.GodementJacquet Langlands.GodementJacquet.SimpleAlgebra
open Langlands.HarmonicAnalysis Langlands.RankinSelberg Langlands.LocalField

section Transport

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
private local instance : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
private local instance : SecondCountableTopology F.Carrier := F.canonicalTopologicalData.secondCountableTopology
private local instance : MeasurableSpace F.Carrier := borel F.Carrier
private local instance : BorelSpace F.Carrier := ⟨rfl⟩
private local instance (k : ℕ) : MeasurableSpace (GeneralLinear (k + 1) F.Carrier) := borel _
private local instance (k : ℕ) : BorelSpace (GeneralLinear (k + 1) F.Carrier) := ⟨rfl⟩
private local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
private local instance (n : ℕ) : IsModuleTopology F.Carrier (Matrix (Fin n) (Fin n) F.Carrier) :=
  inferInstanceAs (IsModuleTopology F.Carrier (Fin n → Fin n → F.Carrier))
private local instance (n : ℕ) : BorelSpace (Matrix (Fin n) (Fin n) F.Carrier) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → F.Carrier))

variable {B : Type} [Ring B] [Algebra F.Carrier B] [FiniteDimensional F.Carrier B]
  [Algebra.IsCentral F.Carrier B] [IsSimpleRing B] [TopologicalSpace B] [IsModuleTopology F.Carrier B]
  [IsTopologicalRing B] [MeasurableSpace B] [BorelSpace B]
  {k : ℕ} (e : B ≃ₐ[F.Carrier] Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier)

private local instance : MeasurableSpace Bˣ := borel _
private local instance : BorelSpace Bˣ := ⟨rfl⟩

include e in
omit [FiniteDimensional F.Carrier B] [Algebra.IsCentral F.Carrier B] [IsSimpleRing B]
  [TopologicalSpace B] [IsModuleTopology F.Carrier B] [IsTopologicalRing B]
  [MeasurableSpace B] [BorelSpace B] in
private theorem split_reducedDegree : reducedDegree F.Carrier B = k + 1 :=
  (matrix_size_eq_reducedDegree F.Carrier B F.Carrier (k + 1) ((Algebra.TensorProduct.lid F.Carrier B).trans e)).symm

omit [TopologicalSpace B] [IsModuleTopology F.Carrier B] [IsTopologicalRing B]
  [MeasurableSpace B] [BorelSpace B] in
private theorem split_reducedNormOf (x : B) : reducedNormOf F.Carrier x = (e x).det := by
  let c := (Algebra.TensorProduct.lid F.Carrier B).trans e
  change reducedNorm F.Carrier B F.Carrier (1 ⊗ₜ[F.Carrier] x) = _
  rw [reducedNorm_eq_chart_det_fintype F.Carrier B c]
  simp [c]

private theorem integrable_splitSimpleZeta (μ : Measure B) [μ.IsAddHaarMeasure]
    (φ f : B → ℂ) (hf : ∀ x, ¬IsUnit x → f x = 0) (s : ℂ)
    (h : Integrable (fun g : GeneralLinear (k + 1) F.Carrier => φ (e.symm g.val) * f (e.symm g.val) *
      determinantWeight (normalizedAbsoluteValue F.canonicalTopologicalData) g s) (generalLinearHaar F.Carrier k)) :
    Integrable (simpleZetaIntegrand F.canonicalTopologicalData.normalizedAbs (k + 1) φ f s) μ := by
  let : LocallyCompactSpace (GeneralLinear (k + 1) F.Carrier) :=
    F.canonicalGeneralLinearLocallyCompactSpace (k + 1)
  obtain ⟨η, hη, hconv⟩ := exists_simpleZetaUnitHaar (F := F.Carrier) μ
  let : η.IsHaarMeasure := hη
  let c := splitUnitsEquiv F e
  let η' := Measure.map c.symm η
  let : η'.IsHaarMeasure := c.symm.isHaarMeasure_map η
  let cm := c.symm.toHomeomorph.toMeasurableEquiv
  have hp : MeasurePreserving cm η η' := ⟨cm.measurable, rfl⟩
  have hμ : η' = Measure.haarScalarFactor η' (generalLinearHaar F.Carrier k) • generalLinearHaar F.Carrier k :=
    Measure.isMulLeftInvariant_eq_smul _ _
  have h' : Integrable (fun g : GeneralLinear (k + 1) F.Carrier => φ (e.symm g.val) * f (e.symm g.val) *
      determinantWeight (normalizedAbsoluteValue F.canonicalTopologicalData) g s) η' :=
    hμ.symm ▸ h.smul_measure_nnreal
  have habs : (residueNormalizedAbsoluteValue F.Carrier : F.Carrier → ℝ) = F.canonicalTopologicalData.normalizedAbs :=
    funext F.canonicalTopologicalData.residueNormalizedAbsoluteValue_eq_normalizedAbs
  have hiff := (hconv φ f hf s).1
  rw [habs, split_reducedDegree F e] at hiff
  apply hiff.mpr
  have he : unitZetaIntegrand (F := F.Carrier) φ f s =
      (fun g : GeneralLinear (k + 1) F.Carrier => φ (e.symm g.val) * f (e.symm g.val) *
        determinantWeight (normalizedAbsoluteValue F.canonicalTopologicalData) g s) ∘ cm := by
    funext u
    let g : GeneralLinear (k + 1) F.Carrier := c.symm u
    have hg : e.symm g.val = u.val := congrArg Units.val (c.apply_symm_apply u)
    have hg' : g.val = e u.val := rfl
    change unitZetaIntegrand (F := F.Carrier) φ f s u =
      φ (e.symm g.val) * f (e.symm g.val) * determinantWeight (normalizedAbsoluteValue F.canonicalTopologicalData) g s
    rw [hg, unitZetaIntegrand, reducedNormAbs_apply, habs, split_reducedNormOf F e,
      determinantWeight, hg']
    rfl
  rw [he]
  exact hp.integrable_comp_of_integrable h'

private theorem integrable_dualSplitSimpleZeta (ν : AdditiveHaarMeasure F.Carrier)
    (G : MatrixTestFunction k F.Carrier) (f : B → ℂ) (hf : ∀ x, ¬IsUnit x → f x = 0) (s : ℂ)
    (h : MatrixConverges (normalizedAbsoluteValue F.canonicalTopologicalData) (generalLinearHaar F.Carrier k)
      G s (coefficientIota (fun g : GeneralLinear (k + 1) F.Carrier => f (e.symm g.val)))) :
    Integrable (simpleZetaIntegrand F.canonicalTopologicalData.normalizedAbs (k + 1) (fun x => G (e x)ᵀ)
      (fun x => f (Ring.inverse x)) s) (splitMeasure F ν e) := by
  let : (splitMeasure F ν e).IsAddHaarMeasure := splitMeasure_isAddHaarMeasure F ν e
  let g (x : B) := f (Ring.inverse (e.symm (e x)ᵀ))
  have hg (x : B) (hx : ¬IsUnit x) : g x = 0 := by
    have hnt : ¬IsUnit (e.symm (e x)ᵀ) := by
      rw [isUnit_symm_iff, Matrix.isUnit_transpose, isUnit_map_iff]
      exact hx
    change f (Ring.inverse (e.symm (e x)ᵀ)) = 0
    rw [Ring.inverse_non_unit _ hnt]
    exact hf 0 not_isUnit_zero
  have hcon :
      Integrable (simpleZetaIntegrand F.canonicalTopologicalData.normalizedAbs (k + 1) (fun x => G (e x)) g s) (splitMeasure F ν e) := by
    apply integrable_splitSimpleZeta F e _ _ _ hg
    have heq :
        (fun u : GeneralLinear (k + 1) F.Carrier =>
          G (e (e.symm u.val)) * g (e.symm u.val) *
            determinantWeight (normalizedAbsoluteValue F.canonicalTopologicalData) u s) =
          matrixIntegrand (normalizedAbsoluteValue F.canonicalTopologicalData) G s
            (coefficientIota (fun u => f (e.symm u.val))) := by
      funext u
      change G (e (e.symm u.val)) * f (Ring.inverse (e.symm (e (e.symm u.val))ᵀ)) * _ =
        G u.val * f (e.symm u.invᵀ) * _
      rw [e.apply_symm_apply, ringInverse_symm_transpose]
    rw [heq]
    exact h
  let em := splitMeasurableEquiv F e
  let tm := GodementJacquet.transposeMeasurableEquiv (F := F.Carrier) (k + 1) (k + 1)
  let Mμ := rectangularMeasure ν (k + 1) (k + 1)
  have he : MeasurePreserving em.symm Mμ (splitMeasure F ν e) := ⟨em.symm.measurable, rfl⟩
  have ht := GodementJacquet.measurePreserving_transpose_rectangularMeasure ν (k + 1) (k + 1)
  have hp := he.comp ht
  apply (hp.integrable_comp_emb (em.symm.measurableEmbedding.comp tm.measurableEmbedding)).mp
  have hc := he.integrable_comp_of_integrable hcon
  convert hc using 1
  funext x
  change simpleZetaIntegrand F.canonicalTopologicalData.normalizedAbs (k + 1) (fun y => G (e y)ᵀ)
      (fun y => f (Ring.inverse y)) s (e.symm xᵀ) =
    simpleZetaIntegrand F.canonicalTopologicalData.normalizedAbs (k + 1) (fun y => G (e y)) g s (e.symm x)
  simp only [simpleZetaIntegrand, g, reducedNormPower, e.apply_symm_apply,
    Matrix.transpose_transpose, det_mulLeft_symm, Matrix.det_transpose]

end Transport

/-- Every fixed test and coefficient of an irreducible admissible split model has a
direct and dual rational continuation for one additive Haar measure on the algebra. -/
def SplitSimpleAlgebraZetaContinuationsStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{0} p) (TF : F.TopologicalData),
    letI : TopologicalSpace F.Carrier := TF.topology
    ∀ (k : ℕ) (B : Type) [Ring B] [Algebra F.Carrier B] [FiniteDimensional F.Carrier B]
      [Algebra.IsCentral F.Carrier B] [IsSimpleRing B],
      (B ≃ₐ[F.Carrier] Matrix (Fin (k + 1)) (Fin (k + 1)) F.Carrier) →
      letI : TopologicalSpace B := moduleTopology F.Carrier B
      letI : MeasurableSpace B := borel B
      ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (V : Type) [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ Bˣ V), IsAdmissible π → π.IsIrreducible →
        ∃ μ : Measure B, μ.IsAddHaarMeasure ∧
          ∀ φ : SchwartzBruhat B, ∀ f ∈ simpleCoefficients π, ∃ R Rd : RatFunc ℂ,
            HasShiftedSimpleZetaValue TF.residueCardinality TF.normalizedAbs (k + 1) μ φ f R ∧
            HasShiftedSimpleZetaValue TF.residueCardinality TF.normalizedAbs (k + 1) μ
              (simpleFourier ψ (k + 1) μ φ) (fun x => f (Ring.inverse x)) Rd

set_option maxHeartbeats 2600000 in
/-- The normalized matrix analytic data, the trace Fourier comparison and the
additive-to-multiplicative Haar conversion give the direct and dual continuations. -/
theorem splitSimpleAlgebraZetaContinuations : SplitSimpleAlgebraZetaContinuationsStatement := by
  intro p _ F TF
  obtain rfl := PadicField.TopologicalData.eq_canonicalTopologicalData TF
  intro k B _ _ _ _ _ e
  let : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
  let : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
  let : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
  let : MeasurableSpace F.Carrier := borel _
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let : TopologicalSpace B := moduleTopology F.Carrier B
  let : IsModuleTopology F.Carrier B := ⟨rfl⟩
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F.Carrier B
  let : MeasurableSpace B := borel _
  let : BorelSpace B := ⟨rfl⟩
  intro ψ V _ _ π hπ hirr
  obtain ⟨_, hsdex⟩ := HarmonicAnalysis.padicSelfDualMeasureExists F F.canonicalTopologicalData
  obtain ⟨ν, hsd⟩ := hsdex ψ
  let c := splitUnitsEquiv F e
  let σ := π.comp c.toMonoidHom
  have hσ := isAdmissible_comp_continuousMulEquiv π c hπ
  have hirrσ := (isIrreducible_comp_continuousMulEquiv_iff π c).mpr hirr
  obtain ⟨P, Pd, a, m, hdata⟩ :=
    hasNormalizedMatrixFunctionalEquationData_of_isAdmissible F ψ ν hsd k σ hσ hirrσ
  obtain ⟨b, _, hb⟩ := Padic.exists_integral_regularMatrix_density F k ν
  let μ := splitMeasure F ν e
  let : μ.IsAddHaarMeasure := splitMeasure_isAddHaarMeasure F ν e
  refine ⟨μ, inferInstance, ?_⟩
  rintro φ f ⟨hf, hfzero⟩
  let f' (g : GeneralLinear (k + 1) F.Carrier) := f (e.symm g.val)
  have hf' : f' ∈ biSmoothMatrixCoefficients σ :=
    map_biSmoothMatrixCoefficients_le π c.toMonoidHom c.continuous ⟨_, hf, rfl⟩
  let φ' : MatrixTestFunction k F.Carrier := Hecke.TestFunction.pullback (splitHomeomorph F e).symm φ
  obtain ⟨φd, hpair, _⟩ := hdata.2.2 φ'
  obtain ⟨R, hR⟩ := hdata.1.2.1 φ' ⟨f', hf'⟩
  obtain ⟨Rd, hRd⟩ := hdata.2.1.2.1 φd ⟨f', hf'⟩
  have hFourier : simpleFourier ψ (k + 1) μ φ = fun x => φd (e x)ᵀ := by
    funext x
    rw [show μ = splitMeasure F ν e from rfl, simpleFourier_split]
    exact ((hpair _).2).symm
  refine ⟨RatFunc.C (b : ℂ) * R, RatFunc.C (b : ℂ) * Rd, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hR.1
    refine ⟨⟨a, fun s hs => ?_⟩, ?_⟩
    · rw [simpleZetaShift_eq_jpssShift]
      exact integrable_splitSimpleZeta F e μ φ f hfzero _ (ha s hs)
    · convert hasRationalContinuation_const_mul (b : ℂ) hR.2 using 1
      funext s
      rw [simpleZetaShift_eq_jpssShift]
      exact simpleZetaIntegral_split F ν e hb φ f hfzero _
  · obtain ⟨a, ha⟩ := hRd.1
    refine ⟨⟨a, fun s hs => ?_⟩, ?_⟩
    · rw [hFourier, simpleZetaShift_eq_jpssShift]
      exact integrable_dualSplitSimpleZeta F e ν φd f hfzero _ (ha s hs)
    · convert hasRationalContinuation_const_mul (b : ℂ) hRd.2 using 1
      funext s
      rw [hFourier, simpleZetaShift_eq_jpssShift]
      exact dualZetaIntegral_split F ν e hb φd f hfzero _

end Langlands.Automorphic.DivisionHeckeClass.SplitGamma
