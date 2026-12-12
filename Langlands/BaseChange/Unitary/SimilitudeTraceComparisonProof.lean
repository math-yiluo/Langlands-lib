import Langlands.BaseChange.Unitary.SimilitudeArchimedeanNormConjugacy
import Langlands.BaseChange.Unitary.SimilitudeLocalFibreSums
import Langlands.BaseChange.Unitary.SimilitudePositiveCentreNormProof
import Langlands.BaseChange.Unitary.SimilitudeTraceComparisonOfGlobalInputs
import Langlands.BaseChange.Unitary.SimilitudeTraceFibreGrouping

/-! # The trace comparison from the global tests and the geometric fibres -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory NumberField
open _root_.Algebra
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis s

private theorem value_eq_of_prescribedFactorization
    {S : Finset (Langlands.Global.FinitePlace k)}
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    {f : SimilitudeTensorTest k G U} {φ : SimilitudeTensorTest k H W}
    (t : SimilitudeGlobalFiniteMatch D f φ) (g : RationalGroupPoints k G)
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g))
    (y : normOneSubgroup k H) (a b : ℂ)
    (h : SimilitudePrescribedOrbitalFactorization D t g y a b) :
    b = a / l := by
  obtain ⟨_, _, _, _, _, t', a', b', _, _, _, _, _, _, _, _, ha, hb, _⟩ := h
  have hg₀ := isSimilitudeRegularAt_of_rational g iG D.v₁ D.v₀ hg
  have ht := t'.matching D.v₀
  simp only [eq_self, true_or, decide_true] at ht
  have hsum := ht.sum_eq D.generator D.cyclic.pow_eq_one hg₀ (a' D.v₀) (b' D.v₀)
  refine hb.trans ((congrArg (fun z : ℂ => _ / (l : ℂ) * z) hsum.symm).trans ?_)
  exact (div_mul_eq_mul_div₀ _ _ _).trans (congrArg (fun z : ℂ => z / l) ha.symm)

/-- The stable trace comparison uses the common centralizer measures in the
geometric fibre comparison and the finite trace expansions of the global tests. -/
theorem similitudeStableBaseChangeTraceComparison_of_globalInputs :
    SimilitudeTraceComparisonOfGlobalInputs D := by
  intro hTests hCount hGeom
  refine ⟨similitudePositiveCentreNorm D, ?_⟩
  intro d d' σ hDiag S U W f φ a ht ha
  obtain ⟨t⟩ := ht
  obtain ⟨_, e, e', ε, _, htests⟩ := hTests
  have hTrace : SimilitudeGlobalTraceInputs D d d' σ f.global φ.global := by
    obtain ⟨a', _, _, h⟩ := htests S U W
    exact (h f φ false ⟨t⟩).2.2 (ha.changeChart D)
  exact similitudeTracePairIdentity_of_fibreValues D hCount d d' σ t a hDiag ha hGeom hTrace
    (value_eq_of_prescribedFactorization D t)

end Langlands.BaseChange.Unitary
