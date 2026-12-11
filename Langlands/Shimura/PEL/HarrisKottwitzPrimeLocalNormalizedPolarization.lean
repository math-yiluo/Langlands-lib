import Langlands.AbelianScheme.Tate.AwayTwistBasis
import Langlands.Global.AwayIdeleNormalization
import Langlands.RingTheory.PrimeLocalRationalScalar
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalTransportedPolarization
import Langlands.Shimura.PEL.RationalInput
import Mathlib.RingTheory.SimpleRing.Basic

/-! # Integral polarization attached to a Harris away frame -/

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
open Langlands.GroupScheme.Tate (Index)
open Langlands.Shimura.PEL
open Langlands.TateTwist.Divisibility
  (awayAdeleBasisOf awayAdeleBasisOf_integral geometricAwayIntegralBasis
    primeToFiniteAdeleAction_diagonal)
open Global.PrimeToRationalProfiniteIntegerAdeleComparison (integralEquiv)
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

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "R₀" => Global.primeToIntegralFiniteAdeles p
local notation "Z₀" => Global.PrimeToProfiniteIntegerRing p
local notation "ψ" => D.harrisHodgePELFormBaseChange C R
local notation "Away" => (fun m : ℕ => Nat.Coprime m p)

/-- The extended Harris trace form is integral on the away reference lattice. -/
theorem HarrisKottwitzPrimeLocalDatum.awayReferenceLattice_pairing_integral
    {x y : R ⊗[ℚ] A} (hx : x ∈ Dat.awayReferenceLattice) (hy : y ∈ Dat.awayReferenceLattice) :
    ψ x y ∈ R₀ := by
  let := HarrisKottwitzPrimeLocalDatum.referenceAwayScalarModule (A := A) (p := p)
  have hg (u v : Dat.referenceLattice) :
      ψ ((1 : R) ⊗ₜ[ℚ] (u : A)) ((1 : R) ⊗ₜ[ℚ] (v : A)) ∈ R₀ := by
    rw [D.harrisHodgePELFormBaseChange_tmul, mul_one, mul_one,
      ← Dat.referenceLatticePairing_cast u v, map_intCast]
    exact intCast_mem _ _
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      exact hg u v
    | zero => rw [map_zero]; exact Subring.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Subring.add_mem _ hy hz
    | smul a y _ hy =>
      change ψ ((1 : R) ⊗ₜ[ℚ] (u : A)) ((a : R) • y) ∈ R₀
      rw [map_smul, smul_eq_mul]
      exact Subring.mul_mem _ a.property hy
  | zero => rw [map_zero, LinearMap.zero_apply]; exact Subring.zero_mem _
  | add x z _ _ hx hz => rw [map_add, LinearMap.add_apply]; exact Subring.add_mem _ hx hz
  | smul a x _ hx =>
    change ψ ((a : R) • x) y ∈ R₀
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact Subring.mul_mem _ a.property hx

omit [Fact p.Prime] in
private theorem awayAdeleBasisOf_mul {G₀ : Type} [CommRing G₀]
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (b b' : Z₀ ≃ₗ[Z₀] TateTwist.Divisibility.Away G₀ p)
    (u : Z₀) (hu : b' 1 = b u) (z : R) :
    awayAdeleBasisOf hAway b' z =
      awayAdeleBasisOf hAway b ((integralEquiv hAway u : R) * z) := by
  let := TateTwist.Divisibility.primeToFiniteAdeleModule G₀ hAway
  have h₁ : awayAdeleBasisOf hAway b' 1 = awayAdeleBasisOf hAway b (integralEquiv hAway u) := by
    rw [awayAdeleBasisOf_integral]
    simpa only [map_one, Subring.coe_one, hu] using awayAdeleBasisOf_integral hAway b' (1 : Z₀)
  calc
    awayAdeleBasisOf hAway b' z = z • awayAdeleBasisOf hAway b' 1 := by
      rw [← (awayAdeleBasisOf hAway b').map_smul, smul_eq_mul, mul_one]
    _ = _ := by
      rw [h₁, ← (awayAdeleBasisOf hAway b).map_smul, smul_eq_mul, mul_comm z]

namespace HarrisKottwitzPrimeLocalTuple

variable {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {a : HarrisGeometricPoint S} (η : X.AwayFrame hAway compatibility a)

local notation "T" => Over.mk a.hom
local notation "G" => Γ((T).left, ⊤)
local notation "B" => (Z₀ ≃ₗ[Z₀] TateTwist.Divisibility.Away G p)
local notation "diag" => Units.map (RingHom.toMonoidHom (algebraMap ℚ R))

omit [QuasiSeparatedSpace S] in
private theorem awayPrime_ne_zero (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    (a : HarrisGeometricPoint S) (q : TateTwist.Divisibility.AwayPrime p) :
    (q.val.val : a.Ω) ≠ 0 := by
  let k : Index Away := ⟨q.val.val, q.val.property.pos, q.property⟩
  have hs : IsUnit (q.val.val : Γ(S, ⊤)) := awayIndex_isUnit s k
  have hu : IsUnit (q.val.val : a.Ω) := by
    simpa only [map_natCast] using
      (hs.map a.hom.appTop.hom).map (Scheme.ΓSpecIso (CommRingCat.of a.Ω)).hom.hom
  exact hu.ne_zero

/-- The scaled away pairing is compatible with a basis of the integral twist. -/
def AwayFrame.TwistNormalizes (r : ℚˣ) : Prop :=
  0 < r.val ∧ padicValRat p r.val = 0 ∧
    ∃ b : B, ∀ x y, r.val • X.awayWeil hAway compatibility a (η.1 x) (η.1 y) =
      awayAdeleBasisOf hAway b (ψ x y)

omit [Dat.ReferenceLattice] in
/-- There is a unique positive rational prime-local unit with integral
twist trivialization for the scaled away pairing. -/
theorem AwayFrame.existsUnique_twistNormalizes : ∃! r : ℚˣ, η.TwistNormalizes r := by
  let := scalarExtensionAlgebraModule A A R
  let := Tate.primeToFiniteAdeleAlgebraModule X.abelian T hAway X.rationalAction
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp T hAway
  let := TateTwist.Divisibility.primeToFiniteAdeleModule G hAway
  obtain ⟨t, ht⟩ := η.2
  let b₀ : B := geometricAwayIntegralBasis a.Ω (awayPrime_ne_zero s a)
  let t₀ := awayAdeleBasisOf hAway b₀
  let c := scalarEquivUnit (t.trans t₀.symm)
  have hc (z : R) : t z = t₀ (c.val * z) := by
    apply t₀.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact scalarEquiv_apply (t.trans t₀.symm) z
  have he (r : ℚˣ) (z : R) : r.val • t z = t₀ ((diag r * c).val * z) := by
    rw [← primeToFiniteAdeleAction_diagonal _ hAway, hc]
    change (algebraMap ℚ R r.val) • t₀ (c.val * z) = _
    rw [← t₀.map_smul, smul_eq_mul, ← mul_assoc]
    rfl
  obtain ⟨r, ⟨hr, hrp, hr₀⟩, huniq⟩ := Global.existsUnique_positive_awayIdele_normalization c
  obtain ⟨u, hu⟩ := (Global.awayIdeleValuation_eq_zero_iff (diag r * c)).mp hr₀
  let u' : Z₀ˣ := Units.map (integralEquiv hAway).symm.toMonoidHom u
  let b : B := (LinearEquiv.smulOfUnit u').trans b₀
  have hb : b 1 = b₀ u'.val := by
    change b₀ (u'.val * 1) = b₀ u'.val
    rw [mul_one]
  have huu : (integralEquiv hAway u'.val : R) = (diag r * c).val := by
    rw [← hu]
    change (integralEquiv hAway ((integralEquiv hAway).symm u.val) : R) = (u.val : R)
    rw [RingEquiv.apply_symm_apply]
  refine ⟨r, ⟨hr, hrp, b, fun x y => ?_⟩, ?_⟩
  · rw [ht, he, awayAdeleBasisOf_mul hAway b₀ b u'.val hb, huu]
  · rintro q ⟨hq, hqp, b', hb'⟩
    apply huniq
    refine ⟨hq, hqp, (Global.awayIdeleValuation_eq_zero_iff (diag q * c)).mpr ?_⟩
    let v := scalarEquivUnit (b'.trans b₀.symm)
    have hv : b' 1 = b₀ v.val := (b₀.apply_symm_apply (b' 1)).symm
    refine ⟨Units.map (integralEquiv hAway).toMonoidHom v, Units.ext ?_⟩
    apply t₀.injective
    let : IsSimpleRing A := D.simple
    obtain ⟨x, y, hxy⟩ : ∃ x y, ψ x y = 1 :=
      Langlands.Algebra.bilinForm_baseChange_attains_one (D.harrisHodgePELForm C)
        (Langlands.Algebra.bilinForm_attains_one _ (D.harrisHodgePELForm_nondegenerate C))
    have h₁ := hb' x y
    rw [ht, hxy, he, awayAdeleBasisOf_mul hAway b₀ b' v.val hv, mul_one, mul_one] at h₁
    exact h₁.symm

/-- A normalizing scalar gives integral values on the entire frame lattice. -/
theorem AwayFrame.twistNormalizes_pairing_integral {r : ℚˣ} (hr : η.TwistNormalizes r)
    {x y : X.AwayTate a} (hx : x ∈ η.lattice) (hy : y ∈ η.lattice) :
    ∃ z : TateTwist.Divisibility.Away G p, r.val • X.awayWeil hAway compatibility a x y =
      TateTwist.Divisibility.toRational G Away z := by
  obtain ⟨u, rfl⟩ := η.1.surjective x
  obtain ⟨v, rfl⟩ := η.1.surjective y
  obtain ⟨_, _, b, hb⟩ := hr
  let w : R₀ := ⟨ψ u v, Dat.awayReferenceLattice_pairing_integral
    ((η.apply_mem_lattice_iff u).mp hx) ((η.apply_mem_lattice_iff v).mp hy)⟩
  refine ⟨b ((integralEquiv hAway).symm w), (hb u v).trans ?_⟩
  rw [← awayAdeleBasisOf_integral, RingEquiv.apply_symm_apply]

variable {η}

/-- Normalization of the away twist yields an actual prime-to-`p`
polarization, with a specified positive scaling of the transported one. -/
theorem AwayFrame.LatticeRealization.exists_normalizedPolarization
    [IsLocallyNoetherian S] [ConnectedSpace S] (M : η.LatticeRealization) :
    ∃ (r : ℚˣ) (q : (PrimeLocalIntegers p)ˣ), η.TwistNormalizes r ∧
      PrimeLocalIntegers.toRat p q.val = r.val ∧
      ∃ μ : M.abelian ⟶ M.dualWitness.dual P,
        homToHomP p μ = q.val • M.transportedPolarization ∧
        M.dualWitness.IsPolarization P μ ∧ IsPrimeToPIsogeny p μ := by
  obtain ⟨r, hr, _⟩ := η.existsUnique_twistNormalizes
  have hp := hr.2.1
  have hv : 0 ≤ (r.val : Padic p).valuation := by
    rw [Padic.valuation_ratCast, hp]
  have hi : 0 ≤ (↑(r⁻¹).val : Padic p).valuation := by
    rw [Padic.valuation_ratCast, Units.val_inv_eq_inv_val, padicValRat.inv, hp, neg_zero]
  let q := PrimeLocalIntegers.unitOfRat p r hv hi
  have hq : PrimeLocalIntegers.toRat p q.val = r.val :=
    PrimeLocalIntegers.toRat_unitOfRat p r hv hi
  refine ⟨r, q, hr, hq, M.exists_actualPolarization_of_integral q (hq.symm ▸ hr.1) ?_⟩
  intro x hx y hy
  rw [hq]
  exact η.twistNormalizes_pairing_integral hr hx hy

#print axioms HarrisKottwitzPrimeLocalDatum.awayReferenceLattice_pairing_integral
#print axioms awayPrime_ne_zero
#print axioms awayAdeleBasisOf_mul
#print axioms AwayFrame.existsUnique_twistNormalizes
#print axioms AwayFrame.twistNormalizes_pairing_integral
#print axioms AwayFrame.LatticeRealization.exists_normalizedPolarization

end HarrisKottwitzPrimeLocalTuple

end Langlands.Shimura.CentralSimpleUnitaryData
