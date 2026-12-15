import Langlands.Shimura.PEL.HarrisKottwitzTupleFrame
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCartierSkew
import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittUnramified
import Langlands.Shimura.PEL.HarrisKottwitzPeriodIntegers
import Langlands.Shimura.PEL.HarrisKottwitzVirtualPeriodBasis

/-! # A Harris period frame from coherent finite duality -/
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
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
open HarrisKottwitzPrimeLocalTuple
variable {m : ℕ} (U : FrobeniusExtension.{0} p m)
private local instance (Z : PadicField.{0} p) : CharZero Z.Carrier :=
  Algebra.charZero_of_charZero (Padic p) Z.Carrier
local notation "J" => U.field.Carrier
local notation "O" => virtualIntegers U
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "μ" => homPToHom0 p _ _ X.polarization
local notation "ι" => VirtualWitt.unramified U k

/-- The prescribed unramified field acts through its periodic embedding. -/
abbrev coefficientAlgebra (k : Type) [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k] :
    Algebra J (FractionRing (WittVector p k)) := (VirtualWitt.unramified U k).embedding.toAlgebra

attribute [local instance] coefficientAlgebra

omit [Algebra (PrimeLocalIntegers p) k] [Infinite k] in
theorem coefficient_fixed (a : J) : (σ)^[m] (algebraMap J L a) = algebraMap J L a :=
  ((ι).periodic _).mp ⟨a,rfl⟩

omit [Algebra (PrimeLocalIntegers p) k] [Infinite k] in
theorem coefficient_descent (z : L) (hz : (σ)^[m] z = z) : ∃ a : J, algebraMap J L a = z :=
  ((ι).periodic z).mpr hz

variable (d : VirtualDieudonne.FiniteSource p k) (w : d.D.CoherentDual)
    {I : Type} [Fintype I] [DecidableEq I]
local notation "M" => d.data.realization.obj (X.abelian.pDivisibleGroup p)

/-- From coherent finite Cartier duality and a period basis, obtain a virtual
frame for the tuple with the prescribed field and integral structure. -/
def coherentTupleFrame (B : GeometricChart c θ) (R : Dat.CompletedOrderChart)
    (hu : IsUnramifiedAt (rationalPrimePlace p) K) (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    (b : Module.Basis I W (M).X)
    (u : End0 X.abelian) (hc : ∀ a, Commute u (X.rationalAction a))
    (hf : ∀ x : 𝓞 K, f (algebraMap (𝓞 K) _ x) = r (cmResidueEmbedding θ C.distinguishedEmbedding x))
    (hk : letI := ZMod.algebra k p; Algebra.IsAlgebraic (ZMod p) k)
    (hb : ∀ j, (M).rationalFrobenius^[m] (b.baseChange L j) =
      d.data.pull p k X.abelian X.abelian u.asHom (b.baseChange L j))
    (hm : 0 < m) (s : (PrimeLocalIntegers p)ˣ)
    (hs : X.dualWitness.rationalPullback P X.dualWitness u.asHom μ = (virtualMultiplier m s : ℚ) • μ)
    : TupleFrame X (d.withDual w) U u (coefficient_fixed (k := k) U) := by
  letI : Algebra O L := Algebra.compHom L (algebraMap O J)
  letI : IsScalarTower O J L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i := weilTowerIso P X.dualWitness (d.withDual w)
  have hi := isWeilDual_weilTowerIso P X.dualWitness (d.withDual w)
  have halt := alternatingFrame_of_coherent P X.dualWitness d w μ (by
    let z := X.polarizationNumerator
    exact ⟨z.denominator, z.numerator, z.denominator_pos, z.isPolarization, z.rational_eq⟩)
  exact tupleFrame r X (d.withDual w) U B R hu Kp b i hi halt u hc hf hk
    (coefficient_fixed U) (coefficient_descent U) (periodInteger_iff U (ι).embedding (ι).scalars)
    hb hm s hs (ι).scalars (ι).equivariant

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
