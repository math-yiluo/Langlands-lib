import Langlands.AbelianScheme.Tate.AwayHomFaithfulness
import Langlands.Shimura.PEL.HarrisKottwitzTameSmallRigidity

/-! # Uniqueness of integral Harris isomorphisms at small tame level -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {S : Scheme.{0}} [IsLocallyNoetherian S] [ConnectedSpace S]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {W : TameLevel D p}

open WithAwayLevel

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "V" => R ⊗[ℚ] A

/-- The polarization of a leveled tuple detects its scalar on a connected test. -/
theorem WithAwayLevel.polarization_smul_injective
    (hW : TameLevelSufficientlySmall D p W)
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W) :
    Function.Injective (fun r : PrimeLocalIntegers p => r • x.tuple.polarization) := by
  intro r t hrt
  let a : HarrisGeometricPoint S := Classical.arbitrary _
  obtain ⟨η, _⟩ := x.level.represented a
  obtain ⟨v, _⟩ := hW
  let : Nontrivial R := (DefiniteForms.primeToEvaluation p v).toRingHom.domain_nontrivial
  let : IsSimpleRing A := D.simple
  let : Module.Free ℚ R := Module.Free.of_divisionRing ℚ R
  let : Module.Flat ℚ R := Module.Flat.of_free
  have hrV : Function.Injective (algebraMap R V) :=
    Algebra.TensorProduct.includeLeft_injective (S := R) (algebraMap ℚ A).injective
  let y : x.tuple.AwayTate a := η.1 1
  have hy : y ≠ 0 := by
    intro he
    have hv : (1 : V) = 0 := η.1.injective (he.trans (map_zero η.1).symm)
    exact one_ne_zero (hrV (by simpa only [map_one, map_zero] using hv))
  let hpol := x.tuple.isPolarization.isPrimeToPQuasiIsogeny
  have hi : r • idP p x.tuple.abelian = t • idP p x.tuple.abelian := by
    have he := congrArg (fun k => compP p _ _ _ k hpol.invP) hrt
    simpa only [map_smul, LinearMap.smul_apply, hpol.compP_invP] using he
  have hT := congrArg (fun k =>
    Tate.rationalHomMap (Over.mk a.hom) (fun n => n.Coprime p)
      (homPToHom0 p x.tuple.abelian x.tuple.abelian k) y) hi
  simp only [homPToHom0_smul, map_smul, LinearMap.smul_apply,
    ← homToHomP_id, homPToHom0_homToHomP] at hT
  change PrimeLocalIntegers.toRat p r •
      Tate.rationalHomMap (Over.mk a.hom) (fun n => n.Coprime p)
        (Rationalization.identity x.tuple.abelian) y =
    PrimeLocalIntegers.toRat p t •
      Tate.rationalHomMap (Over.mk a.hom) (fun n => n.Coprime p)
        (Rationalization.identity x.tuple.abelian) y at hT
  rw [Tate.rationalHomMap_identity, LinearMap.id_apply] at hT
  apply PrimeLocalIntegers.toRat_injective
  apply sub_eq_zero.mp
  by_contra hn
  have hz : (PrimeLocalIntegers.toRat p r - PrimeLocalIntegers.toRat p t) • y = 0 := by
    rw [sub_smul, hT, sub_self]
  exact hy (by
    simpa only [inv_smul_smul₀ hn, smul_zero] using
      congrArg (fun z : x.tuple.AwayTate a =>
        (PrimeLocalIntegers.toRat p r - PrimeLocalIntegers.toRat p t)⁻¹ • z) hz)

variable {x y : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W}

/-- Two isomorphisms preserving a sufficiently small level have the same localized map. -/
theorem WithAwayLevel.Iso.hom_eq_of_small (hW : TameLevelSufficientlySmall D p W)
    (e f : Iso x y) : e.tupleIso.iso.hom = f.tupleIso.iso.hom := by
  let a : HarrisGeometricPoint S := Classical.arbitrary _
  obtain ⟨q, hle, hq⟩ := Nat.exists_infinite_primes (p + 1)
  let : Fact q.Prime := ⟨hq⟩
  have hqp : q.Coprime p := hq.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (Fact.out : p.Prime).pos h
    omega)
  have hu := awayIndex_isUnit s ⟨q, hq.pos, hqp⟩
  have he : (e.trans f.symm).tupleIso.iso.hom = idP p x.tuple.abelian := by
    apply Tate.rationalAwayHomPMap_injective hqp hu a.hom
    change (e.trans f.symm).tupleIso.awayMap a = (PrimeToPIso.refl x.tuple).awayMap a
    rw [PrimeToPIso.awayMap_refl, (e.trans f.symm).awayMap_eq_id_of_small hW a]
  change e.tupleIso.iso.hom ≫ f.tupleIso.iso.inv = 𝟙 _ at he
  have hk := congrArg (fun k => k ≫ f.tupleIso.iso.hom) he
  simpa only [Category.assoc, CategoryTheory.Iso.inv_hom_id, Category.comp_id,
    Category.id_comp] using hk

/-- Isomorphisms of leveled tuples on a connected test are unique at sufficiently small level. -/
theorem WithAwayLevel.Iso.eq_of_small (hW : TameLevelSufficientlySmall D p W)
    (e f : Iso x y) : e = f := by
  have he := e.hom_eq_of_small hW f
  have hs : e.tupleIso.scalar = f.tupleIso.scalar := by
    apply Units.ext
    apply x.polarization_smul_injective hW
    dsimp only
    rw [← e.tupleIso.polarization_eq, ← f.tupleIso.polarization_eq, he]
  have hi : e.tupleIso.iso = f.tupleIso.iso := CategoryTheory.Iso.ext he
  cases e with
  | mk e hev =>
    cases f with
    | mk f hfv =>
      have h : e = f := by
        cases e
        cases f
        cases hi
        cases hs
        rfl
      subst f
      rfl

#print axioms WithAwayLevel.polarization_smul_injective
#print axioms WithAwayLevel.Iso.hom_eq_of_small
#print axioms WithAwayLevel.Iso.eq_of_small

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
