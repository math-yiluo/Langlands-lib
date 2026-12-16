import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMPeriod
import Langlands.Shimura.PEL.HarrisTaylorCMPeriodAverage
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCoherentDual
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPFrame
import Langlands.Shimura.PEL.HarrisKottwitzVirtualWeilTower
import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittIndex

/-! # A CM period presentation retaining the integral determinant comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AbelianVariety Langlands.PrimeLocalIntegers Langlands.Global
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualCMModel

variable {M : Type} [Field M] [NumberField M] [IsCMField M]
    {p : ℕ} [Fact p.Prime] {θ : ℂ ≃+* PadicAlgCl p} {r : ℕ} {g : M}
    (T : VirtualCMModel θ r g)

/-- The full order acts on the integral lattice in the regular coordinates. -/
theorem periodFrame_integral (u : ComplexExponentialSystem) (f : u.RegularPeriodFrame T.complexAction)
    (x : 𝓞 M) (y : (u.obj T.complexFibre).periodLattice) :
    ∃ z : (u.obj T.complexFibre).periodLattice,
      f ((x : M) * f.symm ((1 : ℚ) ⊗ₜ[ℤ] y)) = (1 : ℚ) ⊗ₜ[ℤ] z := by
  let := u.periodModule T.complexAction
  let a := baseChangeOrderAction T.complexPoint T.trait.model T.trait.action x
  refine ⟨u.periodMap a.asHom y, ?_⟩
  rw [← smul_eq_mul, f.map_smul, f.apply_symm_apply, u.periodModule_smul,
    T.complexAction_integral]
  change u.rationalPeriodMap ((1 : ℚ) ⊗ₜ[ℤ] a.asHom) _ = _
  rw [u.rationalPeriodMap_tmul, one_smul, LinearMap.baseChange_tmul]

private local instance {k : Type} [Field k] [CharP k p] [PerfectRing k p] :
    CharZero (FractionRing (WittVector p k)) := charZero_of_injective_ringHom
  (DieudonneModule.padicToWittFraction p k).injective

/-- The period and Witt determinants for the same averaged polarization,
with the Betti change of basis in the direction from the rational basis
into integral period coordinates. -/
def PeriodIndex (k : Type) [Field k] [Algebra (ResidueField T.trait.R) k]
    [CharP k p] [PerfectRing k p] (P : Prerequisites.{0}) (u : ComplexExponentialSystem)
    (H : CMTraceBasis M) (d : VirtualDieudonne.FiniteSource p k) (cD : d.D.CoherentDual)
    (f : u.RegularPeriodFrame T.complexAction)
    (Ω : ComplexRiemannForm (u.obj T.complexFibre).periodLattice) : Prop :=
  letI := u.periodModule T.complexAction
  letI := u.periodModule_isScalarTower T.complexAction
  let Δ := d.withDual cD
  let B := T.geometric k
  let J := T.geometricPolarization k P
  let N := Δ.realization.obj (B.pDivisibleGroup p)
  let μ := J.W.cmAverage P (T.geometricAction k) (homToHom0 J.lam) H
  let op := VirtualDatum.frameOperator (P := P) (B := B) (Y := J.W) (Δ := Δ)
    (VirtualDatum.weilTowerIso P J.W Δ) μ
  let ψ := InitialPolarization.averageForm (u.normalizedRegularForm T.complexAction f Ω) H
  let W := WittVector p k
  let F := FractionRing (WittVector p k)
  ∀ (R : Type) [Fintype R] [DecidableEq R] (b : Module.Basis R ℚ M)
    (v : Module.Basis R W N.X) (w : Module.Basis R ℤ (u.obj T.complexFibre).periodLattice),
    let G := Matrix.of (fun i j => ψ (b i) (b j))
    let e := (v.baseChange F).dualBasis
    let O := Matrix.of (fun i j => e i (op (e j)))
    let D := LinearMap.toMatrix b (w.baseChange ℚ) (f.restrictScalars ℚ).toLinearMap
    G.det ≠ 0 ∧ O.det ≠ 0 ∧ wittOrder p k (algebraMap ℚ F G.det) =
      wittOrder p k O.det + 2 * wittOrder p k (algebraMap ℚ F D.det)

/-- A single complex frame and Riemann form give both the comparison away
from the residue characteristic and the determinant identity there. -/
def GeometricPeriodIndexStatement : Prop :=
  ∀ {M : Type} [Field M] [NumberField M] [IsCMField M]
    {p : ℕ} [Fact p.Prime] {θ : ℂ ≃+* PadicAlgCl p} {r : ℕ} {g : M}
    (T : VirtualCMModel θ r g) (k : Type) [Field k] [Algebra (ResidueField T.trait.R) k]
    [IsAlgClosed k] [CharP k p] [PerfectRing k p] (P : Prerequisites.{0})
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (u : ComplexExponentialSystem) (H : CMTraceBasis M) (d : VirtualDieudonne.FiniteSource p k)
    (cD : d.D.CoherentDual),
    ∃ (f : u.RegularPeriodFrame T.complexAction)
      (Ω : ComplexRiemannForm (u.obj T.complexFibre).periodLattice),
      Nonempty ((T.geometricPolarization k P).RegularAway (T.geometricAction k).toRatAlgHom
        (u.normalizedRegularForm T.complexAction f Ω) compatibility hAway
          (Over.mk (𝟙 (Spec (.of k))))) ∧ T.PeriodIndex k P u H d cD f Ω

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualCMModel
