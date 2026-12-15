import Langlands.Shimura.PEL.HarrisKottwitzTuplePeriod
import Langlands.Shimura.PEL.HarrisKottwitzPeriodIsometryLift
import Langlands.Shimura.PEL.HarrisTaylorCMDivisionTorus

/-! # Isometric period coordinates of a Harris tuple -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof
open scoped TensorProduct
open scoped Matrix
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3000
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF' periodFraction periodDVR
open VirtualDatum
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k]
open NumberField IsDedekindDomain.HeightOneSpectrum IsLocalRing
open scoped TensorProduct Langlands.PrimeLocalIntegers KottwitzUnramified.PadicCharts
open Global.AdelicFunctoriality KottwitzLocal KottwitzUnramified KottwitzUnramified.PadicCharts
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum
variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {L₀ : Type} [Field L₀] [NumberField L₀] [IsCMField L₀]
  [Algebra.IsQuadraticExtension ℚ L₀] [Algebra L₀ K] {τ₀ : L₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L₀ K) τ₀)}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p}
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  (r : ResidueField (geometricIntegers p) →+* k)
  [Algebra (PrimeLocalIntegers p) k] [Infinite k]
variable {P : Prerequisites.{0}} {f : PrimeLocalRingOfIntegers K p →+* k}
  (X : HarrisKottwitzPrimeLocalTuple Dat P (Spec.map (CommRingCat.ofHom f)))
  (Δ : VirtualDieudonne p k)
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "M" => Δ.realization.obj (X.abelian.pDivisibleGroup p)
local notation "S" => Module.Dual L (M).RationalSpace
local notation "F" => crystalF M
open HarrisKottwitzPrimeLocalTuple
variable {m : ℕ} (U : FrobeniusExtension.{0} p m)
private local instance (Z : PadicField.{0} p) : CharZero Z.Carrier :=
  Algebra.charZero_of_charZero (Padic p) Z.Carrier
local notation "J" => U.field.Carrier
local notation "O" => virtualIntegers U
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "μ" => homPToHom0 p _ _ X.polarization
variable [Algebra U.field.Carrier (FractionRing (WittVector p k))]
  [Algebra (virtualIntegers U) (FractionRing (WittVector p k))]
  [IsScalarTower (virtualIntegers U) U.field.Carrier (FractionRing (WittVector p k))]
  {I : Type} [Fintype I] [DecidableEq I]

/-- The descended dual of a polarized tuple admits integral isometric coordinates
compatible with the rational algebra action. -/
def tupleIsometry (B : GeometricChart c θ) (R : Dat.CompletedOrderChart)
    (hu : IsUnramifiedAt (rationalPrimePlace p) K) (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    (b : Module.Basis I W (M).X)
    (i : (X.dualWitness.dual P).pDivisibleGroup p ≅ (X.abelian.pDivisibleGroup p).dual Δ.exactness)
    (hi : IsWeilDual X.abelian X.dualWitness Δ i)
    (halt : AlternatingFrame (Δ := Δ) i μ)
    (u : End0 X.abelian) (hc : ∀ a, Commute u (X.rationalAction a))
    (hf : ∀ x : 𝓞 K, f (algebraMap (𝓞 K) _ x) = r (cmResidueEmbedding θ C.distinguishedEmbedding x))
    (hk : letI := ZMod.algebra k p; Algebra.IsAlgebraic (ZMod p) k)
    (hJ : ∀ a : J, (σ)^[m] (algebraMap J L a) = algebraMap J L a)
    (hfix : ∀ z, (σ)^[m] z = z → ∃ a : J, algebraMap J L a = z)
    (hint : ∀ a : J, a ∈ Set.range (algebraMap O J) ↔ algebraMap J L a ∈ (algebraMap W L).range)
    (hb : ∀ j, (M).rationalFrobenius^[m] (b.baseChange L j) =
      Δ.pull p k X.abelian X.abelian u.asHom (b.baseChange L j))
    (d : Wˣ) (G : FixedForm F (Δ.pull p k X.abelian X.abelian u.asHom) m hJ
      (frameOperator (Δ := Δ) i μ) (Units.map (algebraMap W L).toMonoidHom d)) :
    {e : PeriodIsometry C U G (fun a => Δ.pull p k X.abelian X.abelian (X.rationalAction a).asHom) //
      ∀ x, e.frame x ∈ fixedLattice F (Δ.pull p k X.abelian X.abelian u.asHom) m hJ (b.baseChange L) hb hfix O ↔ x ∈ periodReference U Dat} := by
  have hd : Module.finrank ℚ A = Fintype.card I := by
    rw [← Module.finrank_eq_card_basis b, HarrisTaylor.harris_algebra_finrank D]
    exact (Δ.realization.finrank_eq_height _ _ (X.abelian.pDivisibleGroup_hasHeight p X.dimension)).symm
  have hpol : X.dualWitness.IsRationalPolarization P μ := by
    let z := X.polarizationNumerator
    exact ⟨z.denominator, z.numerator, z.denominator_pos, z.isPolarization, z.rational_eq⟩
  exact liftPeriodIsometry U M _ hJ b hb hfix hint Kp
    (periodPullOfAction Δ X.rationalAction.toRingHom u hc) (tuplePull X Δ) (tuplePull_tmul X Δ) hk
    (tupleGenerator B r R hu X Δ b i hi u hc hf) hd _ d G
    (frameOperator_bijective (Δ := Δ) i μ hpol).2 halt
    (fun a => frameOperator_adjoint (Δ := Δ) i μ hi _ _ (X.rationalAction_involutionCompatible a))
    (frameOperator_selfDual (Δ := Δ) i X.polarization X.isPolarization)

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
