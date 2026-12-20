import Langlands.Endoscopy.SimultaneousTransfer.GermExpansion
import Langlands.Endoscopy.SimultaneousTransfer.FourierSymmetry

noncomputable section
open Filter Topology MeasureTheory
namespace Langlands.Endoscopy.SimultaneousTransfer.GermAction
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation Weighted.OrbitalGerm

universe u v w z r
variable {B : Tests.{v,z}} (P : GermAction.{v,z,w} B)
  (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (V : Type r) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [TopologicalSpace V] [IsModuleTopology F V] [ContinuousSMul F V] [MeasurableSpace V] [BorelSpace V]

/-- A local orbital quotient obtained by restricting global cuspidal tests.
The rows after dilation may be reindexed and rescaled near zero. -/
structure LieChart where
  ψ : UnitaryAdditiveCharacter F
  form : LinearMap.BilinForm F V
  symmetric : form.IsSymm
  nonsingular : form.Nondegenerate
  μ : AdditiveHaarMeasure V
  cusp : Submodule ℂ (SchwartzBruhat V)
  fourier : ∀ f ∈ cusp, pairingFourierSB ψ symmetric nonsingular μ f ∈ cusp
  dilate : ∀ s : Fˣ, ∀ f ∈ cusp, scalarDilation s f ∈ cusp
  project : cusp →ₗ[ℂ] B.Q
  onto : Function.Surjective project
  index : Fˣ → B.Index → B.Index
  tendsto : ∀ s, Tendsto (index s) P.near P.near
  scale : Fˣ → B.Index → ℂ
  row : ∀ s : Fˣ, ∀ f : cusp, ∀ᶠ i in P.near,
    B.eval i (project ⟨scalarDilation s f.val, dilate s _ f.property⟩) =
      scale s i * B.eval (index s i) (project f)
  U : Set V
  neighborhood : U ∈ 𝓝 (0 : V)
  compare : ∀ f : cusp, Function.support f.val ⊆ U → ∀ᶠ i in P.near,
    B.eval i (P.hat (project f)) = B.eval i
      (project ⟨pairingFourierSB ψ symmetric nonsingular μ f.val, fourier _ f.property⟩)

namespace LieChart
variable {P F V} (L : P.LieChart F V)

/-- Restriction followed by passage to the quotient of orbital germs. -/
def lie : LieFourier F V (LocalTests B P.near) where
  ψ := L.ψ
  form := L.form
  symmetric := L.symmetric
  nonsingular := L.nonsingular
  μ := L.μ
  cusp := L.cusp
  fourier := L.fourier
  dilate := L.dilate
  J := P.germ.comp L.project
  onto := (Submodule.mkQ_surjective _).comp L.onto
  kernel := by
    intro s f hf
    apply (P.germ_zero _).mpr
    have h := (L.tendsto s).eventually ((P.germ_zero _).mp hf)
    filter_upwards [L.row s f, h] with i hi he
    rw [hi, he, mul_zero]

theorem compare_germ (f : L.cusp) (hf : Function.support f.val ⊆ L.U) :
    P.germ (P.hat (L.project f)) = L.lie.transform f := by
  change P.germ (P.hat (L.project f)) = P.germ (L.project (L.lie.hat f))
  rw [← sub_eq_zero, ← map_sub]
  apply (P.germ_zero _).mpr
  filter_upwards [L.compare f hf] with i hi
  rw [map_sub, hi]
  exact sub_self _

/-- Realization of regular approximants through tests supported in the
elliptic part of the chart. -/
structure Expansion where
  germs : L.lie.GermExpansion
  regular : ∀ f ∈ germs.toDensity.regular L.U, L.project f ∈ P.regular

namespace Expansion
variable {L} (A : L.Expansion) [ZeroDimensionalSpace V]

include A in
theorem approximate (x : B.Q) : ∃ b ∈ P.regular, P.germ (P.hat b) = P.germ x := by
  obtain ⟨f, hf, h⟩ := A.germs.approximate L.neighborhood (P.germ x)
  refine ⟨L.project f, A.regular _ hf, (L.compare_germ f ?_).trans h⟩
  change Function.support f.val ⊆ A.germs.ell ∩ L.U at hf
  exact fun _ hv => (hf hv).2

include A in
theorem fixed (x : B.Q) (hx : x ∈ P.action.invariants) :
    ∃ b ∈ P.regularFixed, P.germ (P.hat b) = P.germ x :=
  P.approximate x hx (A.approximate x)

end Expansion
end LieChart

/-- A realization over a fixed field, with the finite-dimensional Lie algebra
and the expansion allowed to vary between stable descents. -/
structure Realization where
  space : Type r
  [add : AddCommGroup space]
  [module : Module F space]
  [dim : FiniteDimensional F space]
  [topology : TopologicalSpace space]
  [moduleTopology : IsModuleTopology F space]
  [smul : ContinuousSMul F space]
  [measurable : MeasurableSpace space]
  [borel : BorelSpace space]
  [zeroDim : ZeroDimensionalSpace space]
  chart : P.LieChart F space
  expansion : chart.Expansion

attribute [instance] Realization.add Realization.module Realization.dim Realization.topology
  Realization.moduleTopology Realization.smul Realization.measurable Realization.borel Realization.zeroDim

end Langlands.Endoscopy.SimultaneousTransfer.GermAction
