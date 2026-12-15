import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMForm
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMPeriod
import Langlands.Shimura.PEL.HarrisKottwitzVirtualDiagonalWeil
import Langlands.Shimura.PEL.HarrisTaylorCMPeriodAverage
import Langlands.AbelianScheme.Tate.AwayAdelicTransport

/-! # The diagonal Weil frame from the CM comparison -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open Langlands.CentralSimple Langlands.BaseChange.Unitary
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 300000
open Langlands.GroupScheme.SU3Root VirtualAway
open Langlands.Global.PrimeToFiniteAdeleCoordinates
open scoped NumberField
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {p : ℕ} {M : Type} [Field M] [Algebra ℚ M] (t : KottwitzTriple D p M)

variable {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}

open KottwitzLocal HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "Af" => PrimeToFiniteAdeles p
local notation "S" => D.similitudeSubfield t.rational
local notation "κ" => LocalResidueClosure v.1
local notation "tw" => Γ((pt).left, ⊤)
open VirtualAway
namespace VirtualReference

variable (Z : VirtualReference C P v r hAway t.rational)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
local notation "act" => endAction pt hAway Z.X.abelian
local notation "MU" => TateTwist.Divisibility.primeToFiniteAdeleModule tw hAway
variable (hD : D.IsDivision)
variable (I : RationalIdempotentImage (Z.diagonalEnd hD))
local notation "MI" => GroupScheme.Tate.primeToFiniteAdeleModule I.image.toGrp pt hAway
local notation "tm" => Tate.primeToFiniteAdeleHomMap pt hAway

local notation "Away" => (fun m : ℕ => Nat.Coprime m p)
local notation "rt" => Tate.rationalHomMap pt Away

section Transfer
variable {B : AbelianScheme (Spec (.of (LocalResidueClosure v.1)))}
  {α : (D.similitudeSubfield t.rational) →+* End0 B}
  (e : Z.DiagonalIsogeny hD I B α) (a : A)
local notation "MB" => GroupScheme.Tate.primeToFiniteAdeleModule B.toGrp pt hAway

private theorem translated_tate (x : Tate.RationalAway B pt p) :
    rt (e.translated a) x = act (Z.X.action a) (tm I.j (rt e.iso.hom x)) := by
  exact (LinearMap.congr_fun (Tate.rationalHomMap_comp pt Away e.iso.hom
    (comp0 _ _ _ I.j (Z.X.action a).asHom)) x).trans
      (LinearMap.congr_fun (Tate.rationalHomMap_comp pt Away I.j (Z.X.action a).asHom)
        (rt e.iso.hom x))

local notation "pair[" W "]" => rationalWeilAlongHom0BilinearMap P.preservation
  P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  (W).hasDual (W).geometry (W).inverseBundle (W).evaluation compatibility pt

/-- Transfer a single rational pairing row across the diagonal isogeny. -/
def transferRow (W : DualWitness B)
    (η : letI := MB; (Af ⊗[ℚ] S) ≃ₗ[Af] Tate.RationalAway B pt p)
    (δ : letI := MU; TateTwist.Divisibility.RationalAway tw p ≃ₗ[Af] Af)
    (hη : ∀ b : S, ∀ x, rt (α b).asHom (η x) = η (x * (1 ⊗ₜ[ℚ] b)))
    (l : S →ₗ[ℚ] ℚ)
    (hl : ∀ x : S, δ (pair[W] (W.rationalPullback P Z.X.dualWitness (e.translated a)
      Z.X.polarization) Away (η 1) (η (1 ⊗ₜ[ℚ] x))) = algebraMap ℚ Af (l x)) :
    DiagonalWeilFrame t Z compatibility hD I a where
  frame := by
    letI := MB
    letI := MI
    exact η.trans (Tate.primeToFiniteAdeleIso pt hAway e.iso)
  twist := δ
  right := by
    intro b x
    have he := congrArg (fun f : Hom0 B I.image => rt f (η x)) (e.equivariant b).symm
    exact (LinearMap.congr_fun (Tate.rationalHomMap_comp pt Away e.iso.hom
      (Z.diagonalAction hD I b).asHom) (η x)).symm.trans
        (he.trans ((LinearMap.congr_fun (Tate.rationalHomMap_comp pt Away (α b).asHom
          e.iso.hom) (η x)).trans (congrArg (rt e.iso.hom) (hη b x))))
  row := l
  pairing := by
    intro x
    let Y := Z.X.dualWitness
    have hp := rationalWeilAlongHom0BilinearMap_pullback P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual Y.hasDual
      W.geometry Y.geometry W.inverseBundle W.evaluation Y.inverseBundle Y.evaluation
      (W.additivity P Y) compatibility rationalWeilFunctoriality pt Away (e.translated a)
      Z.X.polarization (η 1) (η (1 ⊗ₜ[ℚ] x))
    rw [translated_tate t Z hD I e a, translated_tate t Z hD I e a] at hp
    exact (congrArg δ hp).trans (hl x)

omit [IsTotallyComplex K] in
private theorem change_algebra {N : Type} [Field N] [NumberField N] [IsCMField N]
    (J : InitialPolarization P B) (ρ : N →+* End0 B) (ψ : LinearMap.BilinForm ℚ N)
    (U : J.RegularCoordinates ρ ψ compatibility hAway pt) (H : CMTraceBasis N) (c : N)
    (alg : Algebra ℚ N) :
    let L := InitialPolarization.averageForm ψ H
    letI := alg
    ∃ (η : letI := MB; (Af ⊗[ℚ] N) ≃ₗ[Af] Tate.RationalAway B pt p)
      (δ : letI := MU; TateTwist.Divisibility.RationalAway tw p ≃ₗ[Af] Af)
      (l : N →ₗ[ℚ] ℚ),
      (∀ b : N, ∀ x, rt (ρ b).asHom (η x) = η (x * (1 ⊗ₜ[ℚ] b))) ∧
      (∀ x : N, δ (pair[J.W] (comp0 _ _ _ (ρ c).asHom
        (J.W.cmAverage P ρ (homToHom0 J.lam) H)) Away (η 1) (η (1 ⊗ₜ[ℚ] x))) =
          algebraMap ℚ Af (l x)) ∧ ∀ x, l x = L 1 (c * x) := by
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  exact ⟨U.frame, U.twist, (InitialPolarization.averageForm ψ H 1).comp (LinearMap.mul ℚ N c),
    U.right, U.scaled_average H c, fun _ => rfl⟩

end Transfer

local notation "g" => (⟨(D.rationalInvolution.underlyingUnit t.rational : A),
  Algebra.self_mem_adjoin_singleton _ _⟩ : S)

/-- In a CM lift the diagonal row has the averaged period formula with the
same field factor that compares the rational polarizations. -/
theorem exists_cmWeilFrame (θ : ℂ ≃+* PadicAlgCl p) (hell : IsElliptic D t.rational)
    (u : ComplexExponentialSystem) (a : A) :
    letI := D.finite
    letI := D.similitudeSubfieldField t.rational hD
    letI := D.similitudeSubfieldBaseAlgebra t.rational
    letI : NumberField (S) := NumberField.of_module_finite K _
    letI := virtualFieldCM D C hD t.rational hell
    ∀ (T : VirtualCMModel θ r g) [Algebra (ResidueField T.trait.R) κ]
      (e : Z.DiagonalIsogeny hD I (T.geometric κ) (T.geometricAction κ)) (H : CMTraceBasis (S)),
    let J := T.geometricPolarization κ P
    ∃ (f : u.RegularPeriodFrame T.complexAction)
      (Ω : ComplexRiemannForm (u.obj T.complexFibre).periodLattice) (c : S)
      (Q : DiagonalWeilFrame t Z compatibility hD I a),
      J.W.rationalPullback P Z.X.dualWitness (e.translated a) Z.X.polarization =
        comp0 _ _ _ (T.geometricAction κ c).asHom
          (J.W.cmAverage P (T.geometricAction κ) (homToHom0 J.lam) H) ∧
      ∀ x, Q.row x = InitialPolarization.averageForm
        (u.normalizedRegularForm T.complexAction f Ω) H 1 (c * x) := by
  let alg : Unit → Algebra ℚ (S) := fun _ => inferInstance
  let := D.finite
  let := D.similitudeSubfieldField t.rational hD
  let := D.similitudeSubfieldBaseAlgebra t.rational
  let : NumberField (S) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD t.rational hell
  intro T _ e H J
  let : IsAlgClosed κ := (placeClosedResidue_isAlgClosure v.1).1
  obtain ⟨f, Ω, ⟨F⟩⟩ := T.exists_geometricPeriod κ P compatibility hAway u
  let ψ := u.normalizedRegularForm T.complexAction f Ω
  obtain ⟨U⟩ := J.nonempty_regularCoordinates (T.geometricAction κ) ψ compatibility hAway pt F
  obtain ⟨c, hc⟩ := Z.exists_translated_cmFactor hD I θ hell T e a J.W _ J.rational H
  obtain ⟨η, δ, l, hη, hl, hr⟩ := change_algebra compatibility J (T.geometricAction κ) ψ
    U H c (alg ())
  refine ⟨f, Ω, c, transferRow t Z compatibility hD I e a J.W η δ hη l ?_, hc, hr⟩
  intro x
  erw [hc]
  exact hl x

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
