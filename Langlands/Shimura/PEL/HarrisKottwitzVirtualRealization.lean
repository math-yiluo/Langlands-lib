import Langlands.Shimura.PEL.HarrisKottwitzVirtualDatum
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualWeil
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualPTower
import Langlands.Shimura.PEL.HarrisKottwitzRegularTriples
import Langlands.Geometry.FormalGroup.DieudonneRationalRealization
import Langlands.Geometry.FormalGroup.DieudonneTangentStatement
import Langlands.Geometry.FormalGroup.PDivisibleSplitOrderAction
import Langlands.GroupScheme.Cartier.FiniteSchemeDualCharacters
import Langlands.Global.PrimeToFiniteAdeleCoordinates

/-! # Local comparisons for virtual objects and changes of polarization -/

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

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

section Duality

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]

local notation "Tower" => PDivisibleGroup (CommRingCat.of k) p
local notation "W" => WittVector p k

/-- Dieudonné theory with a chosen natural identification on Cartier dual towers. -/
structure VirtualDieudonne where
  [charP : CharP k p]
  [perfect : PerfectRing k p]
  exactness : FiniteCartierDualExactnessStatement.{0}
  realization : DieudonneRealization p k
  cotangent : realization.CompatibleWithCotangent
  dual : ∀ G : Tower, (realization.obj (G.dual exactness)).X ≃ₗ[W] (realization.obj G).dual.X
  intertwines : ∀ G : Tower, (realization.obj (G.dual exactness)).Intertwines
    (realization.obj G).dual (dual G).toLinearMap
  natural : ∀ (G H : Tower) (f : G ⟶ H) (x : (realization.obj (G.dual exactness)).X),
    dual H ((realization.mapHom _ _ (PDivisibleGroup.Hom.dual f exactness)).val x) =
      (dual G x).comp (realization.mapHom G H f).val

/-- Rational restriction to the tower, in the unbundled Hom notation. -/
def virtualTowerMap {X Y : AbelianScheme (Spec (CommRingCat.of k))} (f : Hom0 X Y) :
    PDivisibleGroup.RationalHom (X.pDivisibleGroup p) (Y.pDivisibleGroup p) :=
  (rationalPDivisibleGroupFunctor (CommRingCat.of k) p).map
    (f : Rationalization.of X ⟶ Rationalization.of Y)

/-- Contravariant realization of a rational abelian morphism. -/
def VirtualDieudonne.pull (Δ : VirtualDieudonne p k)
    (X Y : AbelianScheme (Spec (CommRingCat.of k))) (f : Hom0 X Y) :=
  letI := Δ.charP
  letI := Δ.perfect
  Δ.realization.rationalMap (G := X.pDivisibleGroup p) (H := Y.pDivisibleGroup p)
    (virtualTowerMap p k (X := X) (Y := Y) f)

end Duality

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

variable {h : RationalProfiniteIntegerAdeleComparison}
  (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})

local notation "Af" => PrimeToFiniteAdeles p
local notation "κ" => LocalResidueClosure v.1
local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "R" => D.rationalInvolution

namespace VirtualDatum

variable (X : VirtualDatum C P v r)

/-- A changed rational form on the geometric object, prior to imposing positivity. -/
abbrev changeForm (b : End0 X.abelian) : Hom0 X.abelian (X.dualWitness.dual P) :=
  comp0 _ _ _ b.asHom X.polarization

/-- A single adelic frame, with the polarization change specified componentwise. -/
def MatchesAway (γ : (R).PrimeToPoints p) (b : PrimeToFinitePlace p → End0 X.abelian) : Prop :=
  letI := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp pt hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((pt).left, ⊤) hAway
  let map := fun f : End0 X.abelian =>
    Tate.rationalHomMap pt (fun m => m.Coprime p) f.asHom
  let weil := fun w => awayAdelicWeilAlongHom0BilinearMap P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability X.dualWitness.hasDual
    X.dualWitness.geometry X.dualWitness.inverseBundle X.dualWitness.evaluation compatibility
    pt (X.changeForm (b w)) hAway
  ∃ (η : (Af ⊗[ℚ] A) ≃ₗ[Af] Tate.RationalAway X.abelian pt p)
    (s : TateTwist.Divisibility.RationalAway Γ((pt).left, ⊤) p ≃ₗ[Af] Af),
    (∀ a x, map (X.action a) (η x) = η ((1 ⊗ₜ[ℚ] a) * x)) ∧
    (∀ x, map X.frobenius (η x) = η (x * (γ.val.1 : Af ⊗[ℚ] A))) ∧
    ∀ w x y, PrimeToFiniteAdeleCoordinates.eval p w (s (weil w (η x) (η y))) =
      PrimeToFiniteAdeleCoordinates.eval p w (D.harrisHodgePELFormBaseChange C Af x y)

end VirtualDatum

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable (U : FrobeniusExtension.{0} p r)
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A

/-- Inverse-opposite transport of the twisted entry, followed on the input side
by arithmetic Frobenius on the scalar factor. -/
def virtualPhi (δ : (R).Points J) (x : V) : V :=
  AlgebraInvolution.changeCoefficients (U.frobenius.restrictScalars ℚ).toAlgHom x *
    ((δ⁻¹).val.1 : V)

namespace VirtualDatum

section
variable {k : Type} [Field k] (B : AbelianScheme (Spec (CommRingCat.of k)))
  (Y : DualWitness B) (Δ : VirtualDieudonne p k)

local notation "G" => B.pDivisibleGroup p
local notation "Gd" => (Y.dual P).pDivisibleGroup p
local notation "W" => WittVector p k
local notation "QW" => FractionRing W
local notation "M" => Δ.realization.obj G

local instance levelFinite (G₁ : PDivisibleGroup (CommRingCat.of k) p) (m : ℕ) :
    IsFinite (G₁.inclusions.obj m).X.hom := (G₁.finiteLocallyFree m).1
local instance levelFlat (G₁ : PDivisibleGroup (CommRingCat.of k) p) (m : ℕ) :
    Flat (G₁.inclusions.obj m).X.hom := (G₁.finiteLocallyFree m).2.1
local instance levelFP (G₁ : PDivisibleGroup (CommRingCat.of k) p) (m : ℕ) :
    LocallyOfFinitePresentation (G₁.inclusions.obj m).X.hom := (G₁.finiteLocallyFree m).2.2

/-- Compare the dual abelian tower with the Cartier dual using the intrinsic
character on every test scheme, including at non-étale levels. -/
def IsWeilDual (i : Gd ≅ (G).dual Δ.exactness) : Prop :=
  ∀ (m : ℕ) (T : Over (Spec (CommRingCat.of k))) (y : T ⟶ ((Gd).inclusions.obj m).X),
    (schemeDualCharacters ((G).inclusions.obj m)).hom.app (Opposite.op T)
      (Additive.ofMul (y ≫ (i.hom.app m).toMul.hom.hom)) =
    dualTorsionCharacter P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability Y.hasDual Y.inverseBundle
      Y.evaluation (p ^ m) y


set_option maxHeartbeats 4000000 in
/-- Compare the dual isocrystal on the actual tower, retaining descent at period `r`.
The last equation evaluates the form on vectors after clearing a Witt denominator. -/
def IsVirtualFrame (δ : (R).Points J) (action : A →ₐ[ℚ] End0 B)
    (π : End0 B) (μ : Hom0 B (Y.dual P)) : Prop :=
  letI := Δ.charP
  letI := Δ.perfect
  let σ := WittVector.FractionRing.frobenius p k
  let map := fun f : End0 B => Δ.pull p k B B f.asHom
  ∃ (i : Gd ≅ (G).dual Δ.exactness) (ι : J →+* QW)
    (η : V →+ Module.Dual QW (M).RationalSpace) (d : QWˣ),
    IsWeilDual B Y Δ i ∧
    (∀ a : ℚ_[p], ι (algebraMap ℚ_[p] J a) = DieudonneModule.padicToWittFraction p k a) ∧
    (∀ a, ι (U.frobenius a) = σ (ι a)) ∧
    (∀ z, z ∈ ι.range ↔ σ^[r] z = z) ∧
    Function.Injective η ∧ Submodule.span QW (Set.range η) = ⊤ ∧
    (∀ (a : J) x, η (a • x) = ι a • η x) ∧
    (∀ (a : A) (x : V) (z : (M).RationalSpace), η ((1 ⊗ₜ[ℚ] a) * x) z = η x (map (action a) z)) ∧
    (∀ (x : V) (z : (M).RationalSpace), η (virtualPhi U δ x) ((M).rationalFrobenius z) = σ (η x z)) ∧
    (∀ (x : V) (z : (M).RationalSpace), η ((virtualPhi U δ)^[r] x) (map π z) = η x z) ∧
    ∀ y, ∃ (a : QWˣ) (l : Module.Dual W (M).X),
      (∀ z, algebraMap W QW (l z) = (a : QW) * η y (1 ⊗ₜ[W] z)) ∧
      ∀ x, η x (Δ.pull p k B (Y.dual P) μ
        (1 ⊗ₜ[W] (Δ.realization.mapHom Gd ((G).dual Δ.exactness) i.hom).val ((Δ.dual G).symm l))) =
          (a : QW) * (d : QW) * ι (D.harrisHodgePELFormBaseChange C J x y)

end

/-- The twisted class of the object with changed form. -/
def MatchesAtP (X : VirtualDatum C P v r) (Δ : VirtualDieudonne p κ)
    (δ : (R).Points J) (b : End0 X.abelian) : Prop :=
  IsVirtualFrame (C := C) U X.abelian X.dualWitness Δ δ X.action X.frobenius (X.changeForm b)

end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
