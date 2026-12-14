import Langlands.Shimura.PEL.HarrisKottwitzTupleBoundary
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFramePolarization
import Langlands.Shimura.PEL.HarrisKottwitzGenericPolarizedAction

/-! # The period representation attached to a polarized tuple -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof
open scoped TensorProduct
open scoped Matrix
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF'
open VirtualDatum
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k]
section Rational
variable {Y : AbelianScheme (Spec (CommRingCat.of k))} {A : Type} [Ring A]
    (Δ : VirtualDieudonne p k) (ρ : A →+* End0 Y) (u : End0 Y)
local notation "M" => Δ.realization.obj (Y.pDivisibleGroup p)
local notation "T" => Δ.pull p k Y Y

/-- The pullbacks of a rational action commuting with a period endomorphism. -/
def periodPullOfAction (hu : ∀ a, Commute u (ρ a)) : PeriodPull A (crystalF M) (T u.asHom) where
  pull := {
    toFun a := T (ρ a).asHom
    map_add' a b := by rw [map_add]; exact Δ.pull_add _ _
    map_zero' := by
      rw [map_zero]
      change T (0 : Hom0 Y Y) = 0
      simpa only [zero_smul, Rat.cast_zero] using Δ.pull_smul 0 (0 : Hom0 Y Y) }
  one := by
    change T (ρ 1).asHom = 1
    rw [map_one]
    change T (homToHom0 (𝟙 Y)) = _
    rw [Δ.pull_ofHom, CategoryTheory.Functor.map_id, Δ.realization.map_id, LinearMap.baseChange_id]
    rfl
  mul a b := by
    change T (ρ (a * b)).asHom = T (ρ b).asHom * T (ρ a).asHom
    rw [map_mul, end0_mul]
    exact Δ.pull_comp _ _
  frobenius a x := Δ.realization.rationalMap_intertwines
    (virtualTowerMap p k (X := Y) (Y := Y) (ρ a).asHom) x
  period a x := by
    have h := (hu a).eq.symm
    rw [end0_mul, end0_mul] at h
    have e := congrArg (fun z : End0 Y => T z.asHom) h
    change T (comp0 Y Y Y u.asHom (ρ a).asHom) = T (comp0 Y Y Y (ρ a).asHom u.asHom) at e
    rw [Δ.pull_comp, Δ.pull_comp] at e
    exact DFunLike.congr_fun e x
end Rational
open NumberField IsDedekindDomain.HeightOneSpectrum IsLocalRing
open scoped TensorProduct Langlands.PrimeLocalIntegers KottwitzUnramified.PadicCharts
open Global.AdelicFunctoriality KottwitzLocal KottwitzUnramified KottwitzUnramified.PadicCharts
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum
variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {L₀ : Type} [Field L₀] [NumberField L₀] [IsCMField L₀]
  [Algebra.IsQuadraticExtension ℚ L₀] [Algebra L₀ K] {τ₀ : L₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L₀ K) τ₀)}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  (r : ResidueField (geometricIntegers p) →+* k) (U : Dat.CompletedOrderChart)
  (hu : IsUnramifiedAt (rationalPrimePlace p) K)
  [Algebra (PrimeLocalIntegers p) k] [Infinite k]
variable {P : Prerequisites.{0}} {f : PrimeLocalRingOfIntegers K p →+* k}
  (X : HarrisKottwitzPrimeLocalTuple Dat P (Spec.map (CommRingCat.ofHom f)))
  (Δ : VirtualDieudonne p k)
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "M" => Δ.realization.obj (X.abelian.pDivisibleGroup p)
local notation "S" => Module.Dual L (M).RationalSpace
local notation "F" => crystalF M
private local instance : RingHomSurjective (WittVector.frobeniusEquiv p k).toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).surjective⟩

variable {I : Type} [Fintype I] [DecidableEq I]
include B r U hu in
/-- A period commuting with the action and a Weil duality identification suffice
for the reduced dual cyclicity criterion. -/
theorem tupleGenerator (b : Module.Basis I W (M).X)
    (i : (X.dualWitness.dual P).pDivisibleGroup p ≅ (X.abelian.pDivisibleGroup p).dual Δ.exactness)
    (hi : IsWeilDual X.abelian X.dualWitness Δ i)
    (u : End0 X.abelian) (hc : ∀ a, Commute u (X.rationalAction a))
    (hf : ∀ x : 𝓞 K, f (algebraMap (𝓞 K) _ x) = r (cmResidueEmbedding θ C.distinguishedEmbedding x)) :
    ∃ v : I → k, Submodule.span k (Set.range fun z => reducedPull M b (tuplePull X Δ z) *ᵥ v) = ⊤ := by
  refine tupleBoundaryGenerator B r U hu X Δ b i
    (periodPullOfAction Δ X.rationalAction.toRingHom u hc) (fun _ => rfl) hf ?_ ?_
  · intro H l
    exact frameOperator_frobenius (Δ := Δ) i (homPToHom0 p _ _ X.polarization) l (dualF F l) (dualF_eval F l)
  · intro H z
    exact frameOperator_adjoint (Δ := Δ) i (homPToHom0 p _ _ X.polarization) hi (X.rationalAction z.val).asHom
      (X.rationalAction (Dat.orderInvolution z).val).asHom (X.rationalAction_involutionCompatible z.val)

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
