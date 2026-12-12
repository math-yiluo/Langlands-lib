import Langlands.Shimura.PEL.HarrisKottwitzVirtualRealization
import Langlands.Shimura.PEL.HarrisKottwitzSimilitudeField

/-! # The reference commutant and correction of the local forms -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

open scoped TensorProduct
open KottwitzLocal HarrisKottwitzPrimeLocalTuple.IntegralRepresentation

local notation "κ" => LocalResidueClosure v.1
local notation "Af" => PrimeToFiniteAdeles p

variable {h : RationalProfiniteIntegerAdeleComparison}
  (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})

variable (γ : D.rationalInvolution.similitudes)

/-- The rational entry alone specifies the reference type. The Tate comparison
here forgets the alternating form. -/
structure VirtualReference (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)) (P : Prerequisites.{0})
    (v : FinitePlacesAbove K (rationalPrimePlace p)) (r : ℕ)
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p) (γ : D.rationalInvolution.similitudes) where
  X : VirtualDatum C P v r
  multiplier : X.multiplier = D.rationalInvolution.multiplier γ
  ρ : (D.similitudeSubfield γ) →+* End0 X.abelian
  faithful : Function.Injective ρ
  centre : ∀ a : K, ρ (algebraMap K (D.similitudeSubfield γ) a) = X.action (algebraMap K A a)
  generator : ρ ⟨((D.rationalInvolution.underlyingUnit γ) : A), Algebra.self_mem_adjoin_singleton _ _⟩ = X.frobenius
  commutant : ∀ f : End0 X.abelian, f ∈ ρ.range ↔ X.Intertwines X f.asHom
  adjoint : ∀ x y : (D.similitudeSubfield γ), D.rationalInvolution (x : A) = (y : A) →
    X.changeForm (ρ x) = comp0 _ _ _ X.polarization
      (X.dualWitness.rationalMap P X.dualWitness (ρ y).asHom)
  tate :
    letI := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk (traitAwayPoint v).hom) hAway
    let map := fun f : End0 X.abelian =>
      Tate.rationalHomMap (Over.mk (traitAwayPoint v).hom) (fun m => m.Coprime p) f.asHom
    ∃ η : (Af ⊗[ℚ] A) ≃ₗ[Af] Tate.RationalAway X.abelian (Over.mk (traitAwayPoint v).hom) p,
      (∀ a x, map (X.action a) (η x) = η ((1 ⊗ₜ[ℚ] a) * x)) ∧
      ∀ b : (D.similitudeSubfield γ), ∀ x, map (ρ b) (η x) = η (x * (1 ⊗ₜ[ℚ] (b : A)))

/-- A rational representative in the fixed field of the commutant. -/
abbrev VirtualChange (γ : D.rationalInvolution.similitudes) := {b : (D.similitudeSubfield γ)ˣ // D.rationalInvolution (b.val : A) = (b.val : A)}

namespace VirtualChange

variable {γ}

def neutral : VirtualChange (D := D) γ := ⟨1, D.rationalInvolution.apply_one⟩
instance : One (VirtualChange (D := D) γ) := ⟨neutral⟩

abbrev value (b : VirtualChange (D := D) γ) : A := b.val.val.val

/-- Equality in the local fixed-field units modulo scalars and norms.
The commuting units are the base change of the regular commutant. -/
def Equivalent (F : Type) [Field F] [Algebra ℚ F] (b b' : VirtualChange (D := D) γ) : Prop :=
  ∃ (a : Fˣ) (z : (F ⊗[ℚ] A)ˣ), Commute z.val (1 ⊗ₜ[ℚ] ((D.rationalInvolution.underlyingUnit γ) : A)) ∧
    1 ⊗ₜ[ℚ] b'.value = (a : F) • ((1 ⊗ₜ[ℚ] b.value) * D.rationalInvolution.baseChange F z.val * z.val)

/-- Triviality of the product above one rational place, after the scalar
adjustment. The fixed-field norm is calculated through the CM centre. -/
def EvenAt (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra ℚ F]
    (b : VirtualChange (D := D) γ) (a : ℚˣ) : Prop :=
  ∃ (e : E) (z : (F ⊗[ℚ] L)ˣ),
    algebraMap E K e = Algebra.norm K ((algebraMap K (D.similitudeSubfield γ) (algebraMap ℚ K (a : ℚ))) * b.val.val) ∧
    algebraMap ℚ F (Algebra.norm ℚ e) = Algebra.norm F z.val

end VirtualChange

private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

variable {γ} {hAway}

/-- Local differences, with the representative at infinity fixed to one. -/
structure VirtualDifferences (γ : D.rationalInvolution.similitudes) (p : ℕ) [Fact p.Prime] where
  away : PrimeToFinitePlace p → VirtualChange (D := D) γ
  atP : VirtualChange (D := D) γ
  finite : {w | away w ≠ 1}.Finite

namespace VirtualDifferences

variable (β : VirtualDifferences (D := D) γ p)

open scoped Classical in
/-- Vanishing of the product obstruction in quadratic norm coordinates. -/
def Unobstructed (L : Type) [Field L] [NumberField L] : Prop :=
  ∃ (s : Finset (PrimeToFinitePlace p)) (a : PrimeToFinitePlace p → ℚˣ) (ap ar : ℚˣ),
    (∀ w, w ∉ s → β.away w = 1 ∧ a w = 1) ∧
    Even ((∑ w ∈ s, if (β.away w).EvenAt L (FiniteCompletion ℚ w.1) (a w) then 0 else 1 : ℕ) +
      (if β.atP.EvenAt L ℚ_[p] ap then 0 else 1) +
      (if (1 : VirtualChange (D := D) γ).EvenAt L ℝ ar then 0 else 1))

/-- One global change localizing to all the prescribed classes. -/
def Localizes (b : VirtualChange (D := D) γ) : Prop :=
  (∀ w : PrimeToFinitePlace p, b.Equivalent (FiniteCompletion ℚ w.1) (β.away w)) ∧
  b.Equivalent ℚ_[p] β.atP ∧ b.Equivalent ℝ 1

end VirtualDifferences

variable (U : FrobeniusExtension.{0} p r)
variable (t : KottwitzTriple D p U.field.Carrier)

/-- The two prescribed polarized classes on a single object. -/
def VirtualDatum.Realizes (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (Δ : VirtualDieudonne p κ) (X : VirtualDatum C P v r) : Prop :=
  X.multiplier = D.rationalInvolution.multiplier t.rational ∧
  X.MatchesAway hAway compatibility t.away (fun _ => 1) ∧ X.MatchesAtP U Δ t.delta 1

namespace VirtualReference

variable (Z : VirtualReference C P v r hAway t.rational)

/-- Comparison with the specified classes after local changes of the form. -/
def Differences (Δ : VirtualDieudonne p κ) (β : VirtualDifferences (D := D) t.rational p) : Prop :=
  Z.X.MatchesAway hAway compatibility t.away (fun w => Z.ρ (β.away w).val.val) ∧
  Z.X.MatchesAtP U Δ t.delta (Z.ρ β.atP.val.val)

/-- Realization of a single rational class by a polarized virtual object. -/
def ChangedBy (b : VirtualChange (D := D) t.rational) (Y : VirtualDatum C P v r) : Prop :=
  ∃ (f : Rationalization.of Y.abelian ≅ Rationalization.of Z.X.abelian) (q : ℚˣ),
    Y.Intertwines Z.X f.hom ∧
    Y.dualWitness.rationalPullback P Z.X.dualWitness f.hom (Z.X.changeForm (Z.ρ b.val.val)) =
      (q : ℚ) • Y.polarization

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
