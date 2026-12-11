import Langlands.AlgebraicGeometry.FiniteEtale.IdentityPoint
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalFramePath
import Langlands.Shimura.PEL.HarrisTaylorCMFieldClasses

/-! # Away levels defined by a frame over an algebraically closed field -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.PEL Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]

set_option hygiene false in
local notation "S" => Spec (CommRingCat.of Ω)
set_option hygiene false in
local notation "c" => HarrisGeometricPoint.identity Ω
local notation "fib" a:max => fiberFunctor (a).hom (a).finiteFibers

private def pathFromIdentity (a : HarrisGeometricPoint S) : fib c ≅ fib a :=
  Classical.choice (geometricPathExists (c).hom a.hom (c).finiteFibers a.finiteFibers)

private theorem pathFromIdentity_unique {a : HarrisGeometricPoint S}
    (α β : fib c ≅ fib a) : α = β := by
  have h : (Aut.of (α ≪≫ β.symm) : FundamentalGroup (c).hom (c).finiteFibers) = 1 :=
    Subsingleton.elim _ _
  have he : α ≪≫ β.symm = Iso.refl (fib c) := congrArg Aut.asIso h
  calc
    α = (α ≪≫ β.symm) ≪≫ β := by simp
    _ = β := by simp [he]

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
  [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀)}
  {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  {P : Prerequisites.{0}} {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
  {X : HarrisKottwitzPrimeLocalTuple Dat P s}
  {h : RationalProfiniteIntegerAdeleComparison}
  {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
  {compatibility : RelativeFiniteWeilTransitionStatement.{0}} {U : TameLevel D p}

/-- Take the level orbit of the identity-point frame transported to each
geometric point. Trivial monodromy makes these orbits compatible. -/
def AwayLevel.ofFieldFrame (U : TameLevel D p) (η : X.AwayFrame hAway compatibility c) :
    X.AwayLevel hAway compatibility U := by
  let transported (a : HarrisGeometricPoint S) : X.AwayFrame hAway compatibility a :=
    AwayFrame.pathEquiv (pathFromIdentity a) η
  refine ⟨fun a => TameOrbit.mk U (fun x => (transported a).1 x), ?_, ?_⟩
  · intro a
    exact ⟨transported a, rfl⟩
  · intro a a' γ
    rw [TameOrbit.postcomp_mk]
    apply congrArg (TameOrbit.mk U)
    funext x
    simp only [transported, Function.comp_apply, AwayFrame.pathEquiv_apply]
    have hp : pathFromIdentity a ≪≫ γ = pathFromIdentity a' := pathFromIdentity_unique _ _
    rw [← hp]
    exact (Tate.rationalTransport_trans torsionFiniteEtale X.abelian (fun m => m.Coprime p)
      (awayIndex_isUnit s) (pathFromIdentity a) γ (η.1 x)).symm

@[simp]
theorem AwayLevel.ofFieldFrame_orbit_identity (η : X.AwayFrame hAway compatibility c) :
    (AwayLevel.ofFieldFrame U η).orbit c = TameOrbit.mk U (fun x => η.1 x) := by
  change TameOrbit.mk U (fun x => (AwayFrame.pathEquiv (pathFromIdentity c) η).1 x) = _
  apply congrArg (TameOrbit.mk U)
  funext x
  rw [AwayFrame.pathEquiv_apply, pathFromIdentity_unique (pathFromIdentity c) (Iso.refl (fib c))]
  exact Tate.rationalTransport_refl torsionFiniteEtale X.abelian (fun m => m.Coprime p)
    (awayIndex_isUnit s) (η.1 x)

/-- Equality of level structures over the field can be checked on the orbit at
the identity point. -/
theorem AwayLevel.ext_orbit_identity {η ξ : X.AwayLevel hAway compatibility U}
    (hηξ : η.orbit c = ξ.orbit c) : η = ξ := by
  apply AwayLevel.ext_orbit
  intro a
  rw [← η.transport (pathFromIdentity a), ← ξ.transport (pathFromIdentity a), hηξ]

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
