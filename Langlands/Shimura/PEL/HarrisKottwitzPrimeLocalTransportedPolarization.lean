import Langlands.AbelianScheme.PolarizedFiniteLevel.PrimeToPPolarizationPullback
import Langlands.AbelianScheme.PolarizedFiniteLevel.QuasiSeparatedDualWitness
import Langlands.AbelianScheme.Tate.AwayWeilReflection
import Langlands.AbelianScheme.Tate.WeilHom0Pullback
import Langlands.AbelianScheme.Tate.WeilRationalFunctorialityProof
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalFrameRealization

/-! # The polarization transported to a Harris lattice realization -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.GroupScheme.Tate (toRational)
open Langlands.Shimura.PEL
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
    {a : HarrisGeometricPoint S} {η : X.AwayFrame hAway compatibility a}
    (M : η.LatticeRealization)

local notation "Away" => (fun m : ℕ => Nat.Coprime m p)
local notation "T" => Over.mk a.hom
local notation "rat" => (CoefficientExtension.toRationalization
  (C := AbelianScheme S) (PrimeLocalIntegers.toRat p))

/-- The dual witness on the realizing abelian scheme. -/
def dualWitness : DualWitness M.abelian := DualWitness.ofQuasiSeparated M.abelian

/-- The localized polarization pulled back along the realizing isomorphism. -/
def transportedPolarization : HomP p M.abelian (M.dualWitness.dual P) :=
  M.dualWitness.pullbackP P p X.dualWitness M.iso.hom X.polarization

local notation "WA" => M.dualWitness
local notation "WB" => X.dualWitness

/-- The pulled-back localized map is a prime-to-`p` polarization. -/
theorem isPrimeToPPolarization_transported [IsLocallyNoetherian S] [ConnectedSpace S] :
    (WA).IsPrimeToPPolarization P p M.transportedPolarization := by
  have hiso : IsPrimeToPQuasiIsogeny p M.iso.hom := inferInstance
  exact (WA).isPrimeToPPolarization_pullbackP P WB (awayIndex_isUnit s) a.hom hiso X.isPolarization

local notation "pulledPairing" => rationalWeilAlongHom0BilinearMap P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  (WA).hasDual (WA).geometry (WA).inverseBundle (WA).evaluation compatibility T

/-- The away pairing of the transported polarization is the pullback of the
original pairing by the realizing isomorphism. -/
theorem rationalWeilAlongHom0BilinearMap_transported
    (x y : Tate.RationalAway M.abelian T p) :
    pulledPairing (homPToHom0 p _ _ M.transportedPolarization) Away x y =
      X.awayWeil hAway compatibility a
        (Tate.rationalIso T Away (Functor.mapIso rat M.iso) x)
        (Tate.rationalIso T Away (Functor.mapIso rat M.iso) y) := by
  have hp :
      homPToHom0 p _ _ M.transportedPolarization =
        rationalDualPullbackHom0 P.preservation P.composition P.unitCoherence
          P.associativity P.comparison P.symmetry P.stability (WA).hasDual (WB).hasDual
          (WA).geometry (WB).geometry (WA).inverseBundle (WA).evaluation (WB).inverseBundle (WB).evaluation
          ((WA).additivity P WB) (homPToHom0 p _ _ M.iso.hom)
          (homPToHom0 p _ _ X.polarization) := by
    simp only [transportedPolarization, DualWitness.pullbackP, rationalDualPullbackHom0,
      homPToHom0_compP, DualWitness.homPToHom0_dualP]
    rfl
  exact (congrArg (fun lam : Hom0 M.abelian ((WA).dual P) => pulledPairing lam Away x y) hp).trans
    (rationalWeilAlongHom0BilinearMap_pullback
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability (WA).hasDual (WB).hasDual (WA).geometry (WB).geometry (WA).inverseBundle
      (WA).evaluation (WB).inverseBundle (WB).evaluation ((WA).additivity P WB)
      compatibility rationalWeilFunctoriality T Away
      (homPToHom0 p _ _ M.iso.hom) (homPToHom0 p _ _ X.polarization) x y).symm

/-- A positive prime-local unit with integral pairing on the frame lattice
gives an actual prime-to-`p` polarization on the realizing abelian scheme. -/
theorem exists_actualPolarization_of_integral [IsLocallyNoetherian S] [ConnectedSpace S]
    (r : (PrimeLocalIntegers p)ˣ) (hr : 0 < PrimeLocalIntegers.toRat p r.val)
    (hint : ∀ x ∈ η.lattice, ∀ y ∈ η.lattice,
      ∃ z : TateTwist.Divisibility.Away Γ((T).left, ⊤) p,
        PrimeLocalIntegers.toRat p r.val • X.awayWeil hAway compatibility a x y =
          TateTwist.Divisibility.toRational Γ((T).left, ⊤) Away z) :
    ∃ mu : M.abelian ⟶ (WA).dual P,
      homToHomP p mu = r.val • M.transportedPolarization ∧
      (WA).IsPolarization P mu ∧ IsPrimeToPIsogeny p mu := by
  obtain ⟨mu, hmu⟩ := Langlands.AbelianScheme.DualWitness.exists_actual_of_awayWeil_integral
    P (WA) compatibility torsionFiniteEtale (awayIndex_isUnit s) a.hom
    (r.val • M.transportedPolarization) (by
      intro x y
      let x₀ := toRational M.abelian.toGrp T Away x
      let y₀ := toRational M.abelian.toGrp T Away y
      let e := Tate.rationalIso T Away (Functor.mapIso rat M.iso)
      change ∃ z : TateTwist.Divisibility.Away Γ((T).left, ⊤) p,
        pulledPairing (homPToHom0 p _ _ (r.val • M.transportedPolarization)) Away x₀ y₀ =
          TateTwist.Divisibility.toRational Γ((T).left, ⊤) Away z
      simp only [homPToHom0_smul, rationalWeilAlongHom0BilinearMap_smul,
        M.rationalWeilAlongHom0BilinearMap_transported]
      exact hint (e x₀) ((M.mem_iff _).mpr ⟨x, rfl⟩)
        (e y₀) ((M.mem_iff _).mpr ⟨y, rfl⟩))
  have hp := M.isPrimeToPPolarization_transported
  refine ⟨mu, hmu, (WA).isPolarization_of_homToHomP_eq_positive_smul P hp hr hmu, ?_⟩
  apply isPrimeToPIsogeny_of_homToHomP (awayIndex_isUnit s) a.hom
  rw [hmu]
  exact hp.1.unit_smul r

#print axioms isPrimeToPPolarization_transported
#print axioms rationalWeilAlongHom0BilinearMap_transported
#print axioms exists_actualPolarization_of_integral

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization
