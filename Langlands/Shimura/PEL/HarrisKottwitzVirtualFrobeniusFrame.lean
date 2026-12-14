import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittLattice
import Langlands.Shimura.PEL.HarrisKottwitzVirtualRationalPeriod
import Langlands.Shimura.PEL.HarrisKottwitzVirtualComparisonOperators

/-! # Frobenius-compatible comparisons for virtual twists -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct
namespace VirtualWitt

/-- A comparison over the small field whose extension is an isomorphism
and which respects one step of Frobenius as well as period descent. -/
structure Comparison.Frame {J L V S A : Type} [Field J] [Field L] [Algebra J L]
    [AddCommGroup V] [Module J V] [AddCommGroup S] [Module L S] {r : ℕ}
    (D : Comparison J L V S A r) where
  η : D.space
  bijective : Function.Bijective (D.extend η)
  injective : Function.Injective η.val
  span : Submodule.span L (Set.range η.val) = ⊤
  frobenius : ∀ x z, η.val (D.Φ x) (D.F z) = D.σ (η.val x z)


variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}

variable [IsScalarTower ℚ K A] {p : ℕ} [Fact p.Prime] {r : ℕ}

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable (U : FrobeniusExtension.{0} p r)
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
variable (δ : D.rationalInvolution.Points U.field.Carrier)
variable [Module.Finite ℚ A] {v : FinitePlacesAbove K (rationalPrimePlace p)}
    (X : VirtualTwist v r) (action : A →ₐ[ℚ] End0 X.abelian)
    [CharP (LocalResidueClosure v.1) p] [PerfectRing (LocalResidueClosure v.1) p]
    (d : VirtualDieudonne.FiniteSource p (LocalResidueClosure v.1))

local notation "κ" => LocalResidueClosure v.1
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
local notation "W" => WittVector p κ
local notation "QW" => FractionRing (WittVector p κ)
local notation "M" => d.data.realization.obj (X.abelian.pDivisibleGroup p)

/-- An isomorphism respecting the action and descent suffices to obtain
a Frobenius-compatible one on the same virtual twist. -/
theorem nonempty_frame :
    letI := (unramified U κ).embedding.toAlgebra
    let T := operators U δ d.data action X.frobenius
    (∃ η : T.space, Function.Bijective (T.extend η)) → Nonempty T.Frame := by
  let := (unramified U κ).embedding.toAlgebra
  let T := operators U δ d.data action X.frobenius
  let : CharZero QW := charZero_of_injective_ringHom (unramified U κ).embedding.injective
  change (∃ η : T.space, Function.Bijective (T.extend η)) → Nonempty T.Frame
  rintro ⟨η, hη⟩
  have hπ : Function.Bijective T.π := pull_bijective d.data (B := X.abelian) X.frobeniusIso
  let b := Module.Free.chooseBasis W (M).X
  have hz := d.period _ r U.cyclic.pos X.arithmetic X.abelian X.twist b
  change (M).rationalFrobenius^[r] '' _ = d.data.pull p κ X.abelian X.abelian
    (endPToEnd0 p X.abelian X.frobeniusP).asHom '' _ at hz
  rw [X.rational_frobeniusP] at hz
  obtain ⟨ξ, hb, hi, hs, hf⟩ := T.exists_frame
    (T.witt_fixed_span U.cyclic.pos rfl hπ (b.baseChange QW) hz) η hη
  exact ⟨⟨ξ, hb, hi, hs, hf⟩⟩

end VirtualWitt
end Langlands.Shimura.PEL.KottwitzPointCount
