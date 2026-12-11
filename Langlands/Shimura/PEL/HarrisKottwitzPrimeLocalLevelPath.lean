import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalFramePath
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalPrincipalReduction

/-! # Path transport of finite markings from principal Harris levels -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.PEL
open Langlands.GroupScheme.Tate (Index toRational)
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    [Dat.ReferenceLattice]
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {a b : HarrisGeometricPoint S} {η : X.AwayFrame hAway compatibility a}
    (M : η.LatticeRealization)

local notation "Away" => (fun m : ℕ => Nat.Coprime m p)
local notation "Λ" => Dat.awayReferenceLattice
local notation "B" => M.abelian
local notation "rat" => (CoefficientExtension.toRationalization
  (C := AbelianScheme S) (PrimeLocalIntegers.toRat p))

/-- Realize the actual path transport of the frame on the same abelian scheme. -/
def alongFramePath
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers) :
    (AwayFrame.pathEquiv γ η).LatticeRealization :=
  M.alongPathOfLattice (AwayFrame.pathEquiv γ η) γ (fun w => by
    obtain ⟨x, rfl⟩ := η.1.surjective w
    rw [← AwayFrame.pathEquiv_apply γ η x, AwayFrame.apply_mem_lattice_iff,
      AwayFrame.apply_mem_lattice_iff])

/-- The source marking on the integral Tate group follows finite étale path transport. -/
theorem referenceLatticeEquiv_alongFramePath
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers) (x : Λ) :
    (M.alongFramePath γ).referenceLatticeEquiv x =
      Tate.integralTransport torsionFiniteEtale B Away (awayIndex_isUnit s) γ
        (M.referenceLatticeEquiv x) := by
  let e := Tate.rationalIso (Over.mk b.hom) Away (Functor.mapIso rat M.iso)
  apply GroupScheme.Tate.away_toRational_injective (B).toGrp (Over.mk b.hom) p
  apply e.injective
  rw [M.rationalImage_alongPath γ, M.referenceLatticeEquiv_apply]
  exact ((M.alongFramePath γ).referenceLatticeEquiv_apply x).trans
    (AwayFrame.pathEquiv_apply γ η x)

theorem levelReduction_alongFramePath
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers)
    (k : Index Away) (x : Λ) :
    (M.alongFramePath γ).levelReduction k x =
      Tate.levelTransport torsionFiniteEtale B k.val k.property.1 (awayIndex_isUnit s k)
        γ (M.levelReduction k x) := by
  exact (congrArg (GroupScheme.Tate.evaluation (B).toGrp (Over.mk b.hom) Away k)
    (M.referenceLatticeEquiv_alongFramePath γ x)).trans
    (Tate.evaluation_integralTransport torsionFiniteEtale B Away (awayIndex_isUnit s)
      γ k (M.referenceLatticeEquiv x))

variable [IsLocallyNoetherian S] {U : TameLevel D p}

/-- Reduction of a principal level orbit is compatible with path transport on finite torsion. -/
theorem levelReduction_alongPath (k : Index Away)
    (hU : U.subgroup = Dat.awayPrincipalCongruence k.val)
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers)
    (level : X.AwayLevel hAway compatibility U)
    (ξ : X.AwayFrame hAway compatibility b)
    (hη : level.orbit a = TameOrbit.mk U (fun x => η.1 x))
    (hξ : level.orbit b = TameOrbit.mk U (fun x => ξ.1 x))
    (x : Λ) :
    let hStab := fun g (hg : g ∈ U.subgroup) =>
      ((Dat.mem_awayPrincipalCongruence k.val g).mp (hU ▸ hg)).1
    (M.alongPath ξ level hη hξ hStab γ).levelReduction k x =
      Tate.levelTransport torsionFiniteEtale B k.val k.property.1 (awayIndex_isUnit s k)
        γ (M.levelReduction k x) := by
  intro hStab
  let ζ := AwayFrame.pathEquiv γ η
  have hζ : level.orbit b = TameOrbit.mk U (fun x => ζ.1 x) := by
    rw [← level.transport γ, hη, TameOrbit.postcomp_mk]
    rfl
  have hL : ξ.lattice = ζ.lattice := by
    let := GroupScheme.Tate.primeToIntegralFiniteAdeleModule X.abelian.toGrp (Over.mk b.hom) hAway
    refine Submodule.ext (fun w => ?_)
    have hw := ζ.transport_mem_lattice_iff ξ level hζ hξ hStab (Iso.refl _) w
    simpa only [awayPath, Tate.rationalTransport_refl] using hw
  have he := ((M.alongFramePath γ).levelReduction_eq_iff_orbit hL k hU).mpr
    (hζ.symm.trans hξ)
  exact (DFunLike.congr_fun he x).symm.trans (M.levelReduction_alongFramePath γ k x)

/-- The finite marking of a principal level is monodromy-fixed at the reference point. -/
theorem levelReduction_fixed (k : Index Away)
    (hU : U.subgroup = Dat.awayPrincipalCongruence k.val)
    (level : X.AwayLevel hAway compatibility U)
    (hη : level.orbit a = TameOrbit.mk U (fun x => η.1 x))
    (g : FundamentalGroup a.hom a.finiteFibers) (x : Λ) :
    Tate.levelMonodromy a.hom a.finiteFibers torsionFiniteEtale B k.val k.property.1
        (awayIndex_isUnit s k) g (M.levelReduction k x) = M.levelReduction k x := by
  rw [← Tate.levelTransport_aut]
  exact (M.levelReduction_alongPath k hU g.asIso level η hη hη x).symm

#print axioms alongFramePath
#print axioms referenceLatticeEquiv_alongFramePath
#print axioms levelReduction_alongFramePath
#print axioms levelReduction_alongPath
#print axioms levelReduction_fixed

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization
