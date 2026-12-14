import Langlands.BaseChange.Unitary.SimilitudeIsolatingTestsExistProof
import Langlands.BaseChange.Unitary.SimilitudeProjectedTraceDecomposition

/-! # Specializing matching tests at the prescribed place -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Global Langlands.GroupScheme Langlands.Shimura
open Langlands.Shimura.FiniteUnitary Langlands.Shimura.AlgebraInvolution.SchemeModel
open Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open private base_algebra_entry from Langlands.BaseChange.Unitary.SimilitudeRealizedComparisonNaturality

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  {D : SimilitudeStableBaseChangeGlobalDatum k M L B n l}
  {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [NeZero n]
  {E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n} (C : SimilitudeRealizationCharts D E)

local notation "K₀" => FiniteCompletion k D.v₀
local notation "χ" => affinePointsEquiv D.basis D.involution.involution (CommAlgCat.of k K₀)
local notation "iG" => scalarTorus D.basis D.involution.involution
local notation "G₀" => globalSimilitudeGroup D.basis D.involution.involution
local notation "G₁" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "j₀" => AffineWeil.unit k L G₀
local notation "τ₀" => unitGaloisAut k L G₀ D.generator
local notation "R" => C.comparison D E

/-- The chart comparison using the same maximal-Witt chart as `comparison`. -/
def SimilitudeRealizationCharts.prescribedChart (C : SimilitudeRealizationCharts D E) : SimilitudeChartComparison D E :=
  C.atChart D E (Classical.choose D.quasiSplitAtPrescribed)
    (Classical.choose_spec D.quasiSplitAtPrescribed).2

/-- The prescribed comparison takes scheme regularity back to matrix regularity. -/
theorem SimilitudeRealizationCharts.regular (x : E.base.G)
    (hx : IsSimilitudeRegularAt iG D.v₀ false ((R).base x)) : E.base.IsRegularSemisimple x := by
  obtain ⟨_, T, t, ht, _⟩ := hx
  intro w
  let q := Classical.choose D.quasiSplitAtPrescribed
  have hq := (Classical.choose_spec D.quasiSplitAtPrescribed).2
  let p := (Pi.evalRingHom E.base.unitary.B w).comp C.β.symm.toRingHom
  have hm : (q (((χ) ((R).base x)).val.1 : K₀ ⊗[k] B)).map p =
      (E.base.matrixUnit x).val w := by
    ext i j
    have he : q (((χ) ((R).base x)).val.1 : K₀ ⊗[k] B) i j =
        C.β (E.base.linearMatrix x i j) :=
      base_algebra_entry D q E C.α C.β C.continuous C.continuous_symm C.scalar C.conjugation hq x i j
    change C.β.symm (q (((χ) ((R).base x)).val.1 : K₀ ⊗[k] B) i j) w = _
    rw [he, RingEquiv.symm_apply_apply]
    rfl
  rw [← hm]
  exact similitude_separable_of_torus D.involution D.basis ((R).base x) ht q p

private local instance : IsAffine (G₁).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L G₀
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L G₀).X

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

/-- Matching in matrix coordinates supplies the missing orbital equalities with
exactly the orbital measures used away from the prescribed place. -/
theorem SimilitudeRealizationCharts.localMatch
    {g : RationalGroupPoints k G₀} (A : SimilitudeIsolatingTests D g)
    (hm : (R).baseHaar = A.U.localMeasure D.v₀) (hm' : (R).upperHaar = A.W.localMeasure D.v₀)
    {f : SchwartzBruhat E.base.G} {φ : SchwartzBruhat E.upper.G} (h : RegularStableMatching E f φ)
    {f' : PlaceGroupPoints k G₀ (.inr D.v₀) → ℂ} {φ' : PlaceGroupPoints k G₁ (.inr D.v₀) → ℂ}
    (hf : f' ∘ (R).base = ⇑f) (hφ : φ' ∘ (R).upper = ⇑φ) :
    SimilitudeLocalTestsMatch iG j₀ τ₀ l D.v₀ (A.finiteMatch.baseMeasures D.v₀)
      (A.finiteMatch.twistedMeasures D.v₀) false f' φ' := by
  intro y hy
  obtain ⟨x, rfl⟩ := (R).base.surjective y
  obtain ⟨ho, ht, r, r', _⟩ := A.finiteMatch.matching D.v₀ _ hy
  refine ⟨ho, ht, r, r', fun _ => ?_, by simp⟩
  have hx := C.regular x hy
  let Q := C.prescribedChart
  obtain ⟨a, o, _, h₁, h₂⟩ := Q.fibreSums x (A.finiteMatch.baseMeasures D.v₀)
    (A.finiteMatch.twistedMeasures D.v₀) r r' hx ((R).baseHaar_preserving.map_eq.trans hm)
      ((R).upperHaar_preserving.map_eq.trans hm') ho ht f φ f' φ' hf hφ
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  have he := (h x hx).2.2 a.ordinary a.twisted a.reference a.referenceHaar
    a.ordinaryFrame a.twistedFrame
  exact (he.2 o.ordinary o.twisted ⟨o.ordinaryTransport, o.twistedTransport⟩).2.2

end Langlands.BaseChange.Unitary
