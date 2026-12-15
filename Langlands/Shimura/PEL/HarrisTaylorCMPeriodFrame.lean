import Langlands.Shimura.PEL.HarrisTaylorCMDvrInitialPolarization
import Langlands.Shimura.PEL.HarrisKottwitzSplitWeilFrame
import Langlands.AbelianScheme.Tate.ComplexWeilFrameConstruction
import Langlands.AbelianScheme.ComplexPolarizationRiemannProof
import Langlands.AbelianScheme.ComplexExponentialProof
import Langlands.AbelianScheme.LieProjectorBound
import Batteries.Tactic.OpenPrivate

/-! # Rational period forms for a full-degree complex action -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.Global
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open scoped TensorProduct

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open private Langlands.AbelianScheme.FrobeniusLieRank.lie_dimension from
  Langlands.AbelianScheme.LieProjectorBound

variable {X : AbelianScheme ComplexBase} {d : ℕ}

private theorem complex_dimension (hX : X.HasRelativeDimension d) (u : ComplexExponential X) :
    u.dimension = d := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv
  let : Field Γ(ComplexBase, ⊤) := (e.isField (Field.toIsField ℂ)).toField
  let : Algebra ℂ Γ(ComplexBase, ⊤) := e.symm.toRingHom.toAlgebra
  have hd : Module.finrank Γ(ComplexBase, ⊤) Γ(X.Lie, ⊤) = d :=
    (Langlands.AbelianScheme.FrobeniusLieRank.lie_dimension hX).2
  let : Module ℂ Γ(X.Lie, ⊤) := Module.compHom _ e.symm.toRingHom
  let : IsScalarTower ℂ Γ(ComplexBase, ⊤) Γ(X.Lie, ⊤) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hc : Module.finrank ℂ (Fin u.dimension → ℂ) = Module.finrank ℂ Γ(X.Lie, ⊤) :=
    u.coordinates.finrank_eq
  rw [Module.finrank_pi, ← Module.finrank_mul_finrank ℂ Γ(ComplexBase, ⊤), hd,
    Module.finrank_of_bijective_algebraMap (show Function.Bijective
      (algebraMap ℂ Γ(ComplexBase, ⊤)) from e.symm.bijective), one_mul] at hc
  simpa using hc

variable {M : Type} [Field M] [Algebra ℚ M] [FiniteDimensional ℚ M]
  (i : M →ₐ[ℚ] End0 X)

/-- A regular frame for the rational periods from the full-degree action. -/
def regularCMFrame (hX : X.HasRelativeDimension d) (hd : Module.finrank ℚ M = 2 * d)
    (u : ComplexExponentialSystem) : u.RegularPeriodFrame i := by
  letI := u.periodModule i
  letI := u.periodModule_isScalarTower i
  let V := ℚ ⊗[ℤ] (u.obj X).periodLattice
  apply Classical.choice
  apply Langlands.CentralSimple.nonempty_regularModuleEquiv_of_finrank_eq (K := ℚ)
  rw [hd, ← Module.finrank_baseChange (R := ℝ) (M' := V), (u.obj X).realPeriodEquiv.finrank_eq,
    ← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, Module.finrank_pi,
    Fintype.card_fin, complex_dimension hX]

variable {P : Prerequisites.{0}} (J : InitialPolarization P X)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {p : ℕ} [Fact p.Prime] {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

omit [FiniteDimensional ℚ M] in
/-- The normalized rational Riemann form in any regular period frame
has a compatible away frame for the integral polarization. -/
theorem exists_periodForm (u : ComplexExponentialSystem) (f : u.RegularPeriodFrame i) :
    ∃ Ω : ComplexRiemannForm (u.obj X).periodLattice,
      Nonempty (AwayWeilHom0Frame p hAway P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability J.W.hasDual J.W.geometry
        J.W.inverseBundle J.W.evaluation compatibility (Over.mk (𝟙 ComplexBase))
        (homToHom0 J.lam) M i M (u.normalizedRegularForm i f Ω)) := by
  obtain ⟨ε, hε, hpol⟩ := complexPolarizationRiemann
  obtain ⟨e, he⟩ := hpol P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability P.square P.universality X (u.obj X) J.W.hasDual
    J.W.geometry J.W.inverseBundle J.W.evaluation
  let Ω := e ⟨J.lam, J.pol⟩
  let ψ := u.normalizedRegularForm i f Ω
  let F := u.unitWeilFrame P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability compatibility J.W.hasDual J.W.geometry J.W.inverseBundle
    J.W.evaluation i h ε hε J.lam f Ω (he ⟨J.lam, J.pol⟩) ψ 1 1 (by intro x y; simp [ψ])
  exact ⟨Ω, ⟨(splitWeilHom0Frame p hAway P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability J.W.hasDual J.W.geometry
    J.W.inverseBundle J.W.evaluation compatibility (Over.mk (𝟙 ComplexBase))
    (homToHom0 J.lam) M i M ψ F).val.2⟩⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
