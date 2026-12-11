import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalNormalizedDegree

/-! # Reduction of a realized Harris away frame modulo an invertible level -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.GroupScheme.Tate (Index toRational)
open Langlands.Shimura.PEL Langlands.Scheme.Modules
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)
open HarrisKottwitzPrimeLocalTuple (TameGroup)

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
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    [Dat.ReferenceLattice]

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "V" => R ⊗[ℚ] A
local notation "Λ" => Dat.awayReferenceLattice
local notation "G" => TameGroup D p
local notation "Away" => (fun k : ℕ => Nat.Coprime k p)

private def multiples (m : ℕ) (H : Type) [AddCommGroup H] : AddSubgroup H :=
  AddMonoidHom.range (m • AddMonoidHom.id H)

/-- The additive reduction of the away reference lattice modulo `m`. -/
abbrev HarrisKottwitzPrimeLocalDatum.awayReferenceResidue (m : ℕ) : Type :=
  Λ ⧸ multiples m Λ

private theorem map_multiples {H J : Type} [AddCommGroup H] [AddCommGroup J]
    (m : ℕ) (f : H ≃+ J) : (multiples m H).map f.toAddMonoidHom = multiples m J := by
  ext t
  change (∃ x : H, (∃ y : H, m • y = x) ∧ f x = t) ↔ ∃ z : J, m • z = t
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨f y, (map_nsmul f m y).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨m • f.symm z, ⟨f.symm z, rfl⟩, by rw [map_nsmul, f.apply_symm_apply]⟩

private def rightOperator (g : G) : V →+ V where
  toFun x := x * (g.unop.val.1 : V)
  map_zero' := zero_mul _
  map_add' x y := add_mul x y _

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Fact p.Prime] in
private theorem rightOperator_one (x : V) : rightOperator (1 : G) x = x :=
  mul_one x

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Fact p.Prime] in
private theorem rightOperator_mul (g h : G) (x : V) :
    rightOperator (g * h) x = rightOperator g (rightOperator h x) :=
  (mul_assoc x _ _).symm

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Fact p.Prime] in
private theorem rightOperator_inv_apply (g : G) (x : V) :
    rightOperator g (rightOperator g⁻¹ x) = x := by
  rw [← rightOperator_mul, mul_inv_cancel, rightOperator_one]

/-- The prime-to-`p` source stabilizers acting trivially on the reduction of the
reference lattice modulo `m`. -/
def HarrisKottwitzPrimeLocalDatum.awayPrincipalCongruence (m : ℕ) : Subgroup G where
  carrier := {g | (∀ x : V, rightOperator g x ∈ Λ ↔ x ∈ Λ) ∧
    ∀ x : V, x ∈ Λ → ∃ y : Λ, m • (y : V) = rightOperator g x - x}
  one_mem' := by
    refine ⟨fun x => by rw [rightOperator_one], fun x _ => ⟨0, ?_⟩⟩
    rw [rightOperator_one, sub_self]
    exact nsmul_zero m
  mul_mem' {g h} hg hh := by
    refine ⟨fun x => by rw [rightOperator_mul, hg.1, hh.1], fun x hx => ?_⟩
    obtain ⟨u, hu⟩ := hg.2 (rightOperator h x) ((hh.1 x).mpr hx)
    obtain ⟨v, hv⟩ := hh.2 x hx
    refine ⟨u + v, ?_⟩
    change m • ((u : V) + (v : V)) = rightOperator (g * h) x - x
    rw [nsmul_add, hu, hv, sub_add_sub_cancel, rightOperator_mul]
  inv_mem' {g} hg := by
    have h (x : V) : rightOperator g⁻¹ x ∈ Λ ↔ x ∈ Λ := by
      simpa only [rightOperator_inv_apply] using (hg.1 (rightOperator g⁻¹ x)).symm
    refine ⟨h, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := hg.2 (rightOperator g⁻¹ x) ((h x).mpr hx)
    refine ⟨-y, ?_⟩
    change m • (-(y : V)) = rightOperator g⁻¹ x - x
    rw [smul_neg, hy, rightOperator_inv_apply, neg_sub]

theorem HarrisKottwitzPrimeLocalDatum.mem_awayPrincipalCongruence (m : ℕ) (g : G) :
    g ∈ Dat.awayPrincipalCongruence m ↔
      (∀ x : V, x * (g.unop.val.1 : V) ∈ Λ ↔ x ∈ Λ) ∧
      ∀ x : V, x ∈ Λ → ∃ y : Λ, m • (y : V) = x * (g.unop.val.1 : V) - x := Iff.rfl

namespace HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization

variable {Dat} {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {a : HarrisGeometricPoint S} {η : X.AwayFrame hAway compatibility a}
    (M : η.LatticeRealization)

local notation "T" => Over.mk a.hom
local notation "B" => M.abelian
local notation "rat" => (CoefficientExtension.toRationalization
  (C := AbelianScheme S) (PrimeLocalIntegers.toRat p))
local notation "e" => Tate.rationalIso T Away (Functor.mapIso rat M.iso)
local notation "Torsion" k => GroupScheme.Tate.Level (B).toGrp T (k : Index Away).val

/-- Reduction of a realized frame by evaluation on invertible torsion. -/
def levelReduction (k : Index Away) : Λ →+ Torsion k :=
  (GroupScheme.Tate.evaluation (B).toGrp T Away k).comp M.referenceLatticeEquiv.toAddMonoidHom

/-- The reduced source lattice identifies with the entire geometric torsion group. -/
def levelReductionEquiv (k : Index Away) : Dat.awayReferenceResidue k.val ≃+ Torsion k := by
  let f : Λ ≃+ Tate.AwayAt B a.hom p := M.referenceLatticeEquiv
  have hf := map_multiples (H := Λ) (J := Tate.AwayAt B a.hom p) k.val f
  exact (QuotientAddGroup.congr (multiples k.val Λ) (multiples k.val (Tate.AwayAt B a.hom p))
    f hf).trans (Tate.awayLevelQuotientEquiv B a.hom k)

@[simp] theorem levelReductionEquiv_mk (k : Index Away) (x : Λ) :
    M.levelReductionEquiv k (QuotientAddGroup.mk x) = M.levelReduction k x := rfl

theorem levelReduction_eq_iff (k : Index Away) (x y : Λ) :
    M.levelReduction k x = M.levelReduction k y ↔
      ∃ z : Λ, k.val • z = x - y := by
  rw [← M.levelReductionEquiv_mk, ← M.levelReductionEquiv_mk,
    (M.levelReductionEquiv k).injective.eq_iff, QuotientAddGroup.eq_iff_sub_mem]
  rfl

/-- An equal transported lattice has the same abelian scheme and localized identification. -/
def ofLatticeEq (ξ : X.AwayFrame hAway compatibility a) (hξ : ξ.lattice = η.lattice) :
    ξ.LatticeRealization where
  abelian := M.abelian
  iso := M.iso
  mem_iff x := hξ ▸ M.mem_iff x

variable {ξ : X.AwayFrame hAway compatibility a} (hξ : ξ.lattice = η.lattice)

private theorem levelReduction_right (k : Index Away) (g : G)
    (hg : ∀ x : V, ξ.1 x = η.1 (rightOperator g x)) (x : Λ) :
    let y : Λ := ⟨rightOperator g x, by
      apply (η.apply_mem_lattice_iff _).mp
      rw [← hg, ← hξ]
      exact (ξ.apply_mem_lattice_iff _).mpr x.property⟩
    (M.ofLatticeEq ξ hξ).levelReduction k x = M.levelReduction k y := by
  intro y
  apply congrArg (GroupScheme.Tate.evaluation (B).toGrp T Away k)
  apply GroupScheme.Tate.away_toRational_injective (B).toGrp T p
  apply (e).injective
  exact ((M.ofLatticeEq ξ hξ).referenceLatticeEquiv_apply x).trans
    ((hg x).trans (M.referenceLatticeEquiv_apply y).symm)

/-- Two realized frames of the same lattice give the same finite marking exactly
when their rational maps are in the same right principal congruence orbit. -/
theorem levelReduction_eq_iff_orbit (k : Index Away) {U : TameLevel D p}
    (hU : U.subgroup = Dat.awayPrincipalCongruence k.val) :
    M.levelReduction k = (M.ofLatticeEq ξ hξ).levelReduction k ↔
      TameOrbit.mk U (fun x => η.1 x) = TameOrbit.mk U (fun x => ξ.1 x) := by
  let := precomposition (D := D) (p := p) (X.AwayTate a)
  have hOrbit := RightOrbit.mk_eq_mk U.subgroup (fun x => η.1 x) (fun x => ξ.1 x)
  change (TameOrbit.mk U (fun x => η.1 x) = TameOrbit.mk U (fun x => ξ.1 x) ↔
    ∃ g : G, g ∈ U.subgroup ∧ (fun x => ξ.1 x) = (fun x => η.1 (rightOperator g x))) at hOrbit
  simp only [funext_iff] at hOrbit
  rw [hOrbit, hU]
  constructor
  · intro he
    let := scalarExtensionAlgebraModule A A R
    let := Tate.primeToFiniteAdeleAlgebraModule X.abelian T hAway X.rationalAction
    let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp T hAway
    let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((T).left, ⊤) hAway
    obtain ⟨g, hg⟩ := FormIso.exists_precomp_eq η ξ
    let g₀ := D.harrisPrimeToScalarExtensionContinuousEquiv (D.harrisHodgePELUnit C)
      (D.harrisHodgePELUnit_skew C) p
    let w : ScalarExtensionSimilitudePoints A A R (D.harrisHodgePELForm C) :=
      ScalarExtensionSimilitudePoints.toSimilitudes.symm g
    let u : G := g₀.symm w
    have hu (x : V) : ξ.1 x = η.1 (rightOperator u x) := by
      rw [← hg]
      change η.1 (g.val.1 x) = _
      have hgu : rightOperator u x = g.val.1 x :=
        congrArg (fun v : ScalarExtensionSimilitudePoints A A R
          (D.harrisHodgePELForm C) => v.val.1 x) (g₀.apply_symm_apply w)
      exact congrArg (fun v => η.1 v) hgu.symm
    have hstab (x : V) : rightOperator u x ∈ Λ ↔ x ∈ Λ := by
      rw [← η.apply_mem_lattice_iff, ← hu, ← hξ, ξ.apply_mem_lattice_iff]
    refine ⟨u, ⟨hstab, fun x hx => ?_⟩, hu⟩
    let y : Λ := ⟨rightOperator u x, (hstab x).mpr hx⟩
    have hy : M.levelReduction k y = M.levelReduction k ⟨x, hx⟩ :=
      (M.levelReduction_right hξ k u hu ⟨x, hx⟩).symm.trans
        (DFunLike.congr_fun he _).symm
    obtain ⟨z, hz⟩ := (M.levelReduction_eq_iff k y ⟨x, hx⟩).mp hy
    exact ⟨z, congrArg Subtype.val hz⟩
  · rintro ⟨g, hg, he⟩
    apply AddMonoidHom.ext
    intro x
    let y : Λ := ⟨rightOperator g x, (hg.1 x).mpr x.property⟩
    obtain ⟨z, hz⟩ := hg.2 x x.property
    exact ((M.levelReduction_eq_iff k y x).mpr ⟨z, Subtype.ext hz⟩).symm.trans
      (M.levelReduction_right hξ k g he x).symm

#print axioms map_multiples
#print axioms rightOperator_one
#print axioms rightOperator_mul
#print axioms rightOperator_inv_apply
#print axioms HarrisKottwitzPrimeLocalDatum.mem_awayPrincipalCongruence
#print axioms levelReductionEquiv_mk
#print axioms levelReduction_eq_iff
#print axioms levelReduction_right
#print axioms levelReduction_eq_iff_orbit

end HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization

end Langlands.Shimura.CentralSimpleUnitaryData
