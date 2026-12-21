import Langlands.Endoscopy.Weighted.ScalarOrdinaryClasses
import Langlands.Endoscopy.Weighted.OrdinaryEvaluation

/-! # The transporter period annihilates the ordinary class weights -/

noncomputable section
namespace Langlands.Endoscopy
open MulAction LocalDuality StableOrbit

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace LocalDuality
open TwistedConjugacy
variable {Γ A : Type*} [Group Γ] [CommGroup A] [MulDistribMulAction Γ A]

/-- Pointwise power of a cocycle in commutative coefficients. -/
def cocyclePower (z : Cocycle Γ A) (n : ℕ) : Cocycle Γ A :=
  ⟨fun σ => z.val σ ^ n, fun σ τ => by simp only [z.property, mul_pow, smul_pow']⟩

theorem mk_cocyclePower (z : Cocycle Γ A) (n : ℕ) :
    (Quotient.mk _ z : H1 Γ A) ^ n = Quotient.mk _ (cocyclePower z n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => (pow_zero (z.val σ)).symm))
  | succ n ih =>
    rw [pow_succ, ih]
    exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => (pow_succ (z.val σ) n).symm))

theorem pow_eq_one_of_coboundary (z : Cocycle Γ A) (n : ℕ)
    (a : A) (ha : ∀ σ, σ • a = (z.val σ)⁻¹ ^ n * a) :
    (Quotient.mk _ z : H1 Γ A) ^ n = 1 := by
  rw [mk_cocyclePower]
  change _ = neutral Γ A
  refine Quotient.sound ⟨a, fun σ => ?_⟩
  change 1 = a⁻¹ * z.val σ ^ n * σ • a
  rw [ha, inv_pow]
  group

end LocalDuality

namespace Weighted
section Transporters
variable {Γ G X A : Type*} [Group Γ] [Group G] [CommGroup A]
  [MulAction Γ X] [MulAction G X] [MulDistribMulAction Γ G] [SMulDistribClass Γ G X]
  [MulDistribMulAction Γ A] {x : fixedPoints Γ X}
  (e : isotropy G x →* A) (he : ∀ σ : Γ, ∀ a, e (σ • a) = σ • e a)

private theorem norm_coboundary (g : Transporter G x) (u : G)
    (a : TwistedConjugacy.fixedGroup Γ G) (hu : u • (a.val • x.val) = g.val • x.val)
    [Finite (orbit Γ u)] :
    (Quotient.mk _ (mapCocycle e he (transporterCocycle G x g)) : TwistedConjugacy.H1 Γ A) ^
      Nat.card (orbit Γ u) = 1 := by
  let := Fintype.ofFinite (orbit Γ u)
  have hv (v : orbit Γ u) : v.val • (a.val • x.val) = g.val • x.val := by
    obtain ⟨v, σ, rfl⟩ := v
    have H := congrArg (fun y : X => σ • y) hu
    change σ • (u • (a.val • x.val)) = σ • (g.val • x.val) at H
    rw [smul_distrib_smul, smul_distrib_smul σ a.val, a.property σ, x.property σ, g.property σ] at H
    exact H
  let t (v : orbit Γ u) : isotropy G x := ⟨g.val⁻¹ * v.val * a.val, by
    change (g.val⁻¹ * v.val * a.val) • x.val = x.val
    rw [mul_smul, mul_smul, hv, inv_smul_smul]⟩
  refine pow_eq_one_of_coboundary _ _ (∏ v, e (t v)) fun σ => ?_
  let b := (transporterCocycle G x g).val σ
  have key (v : orbit Γ u) : σ • t v = b⁻¹ * t (σ • v) := by
    apply Subtype.ext
    change σ • (g.val⁻¹ * v.val * a.val) =
      (g.val⁻¹ * σ • g.val)⁻¹ * (g.val⁻¹ * (σ • v.val) * a.val)
    rw [smul_mul', smul_mul', smul_inv', a.property σ]
    group
  change σ • (∏ v, e (t v)) = (e b)⁻¹ ^ _ * _
  rw [Finset.smul_prod']
  simp_rw [← he, key, map_mul, map_inv]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]
  exact congrArg (_ * ·) (Equiv.prod_comp (MulAction.toPerm σ) (fun v => e (t v)))

/-- Taking the base class as the second index of the transporter modulus kills
all the images of the class invariants in commutative cohomology. -/
theorem LieClassPoints.invariant_pow [TopologicalSpace Γ] [Finite (RationalClasses G x)]
    (R : LieClassPoints G x) (hf : ∀ u : G, (orbit Γ u).Finite)
    (hl : ∀ u : G, IsLocallyConstant (fun σ : Γ => σ • u)) (c : RationalClasses G x) :
    mapContinuousH1 e he (invariant G x hl (R.repr c)) ^ transporterModulus R.repr = 1 := by
  let := Fintype.ofFinite (RationalClasses G x)
  let idt : Transporter G x := ⟨1, by rw [one_smul]; exact x.property⟩
  let c₀ := rationalClass G x idt
  obtain ⟨a, ha⟩ := Quotient.exact (show rationalClass G x (R.repr c₀) = rationalClass G x idt
    from R.class_repr c₀)
  change a.val • ((1 : G) • x.val) = (R.repr c₀).val • x.val at ha
  rw [one_smul] at ha
  let u := (R.repr c).val * (R.repr c₀).val⁻¹
  have hu : u • (a.val • x.val) = (R.repr c).val • x.val := by
    unfold u
    rw [ha, mul_smul, inv_smul_smul]
  let := (hf u).to_subtype
  have hd : Nat.card (orbit Γ u) ∣ transporterModulus R.repr := by
    unfold transporterModulus
    exact Finset.dvd_prod_of_mem (fun k : RationalClasses G x × RationalClasses G x =>
      Nat.card (orbit Γ ((R.repr k.1).val * (R.repr k.2).val⁻¹))) (Finset.mem_univ (c, c₀))
  obtain ⟨n, hn⟩ := hd
  rw [hn, pow_mul]
  have h : mapContinuousH1 e he (invariant G x hl (R.repr c)) ^ Nat.card (orbit Γ u) = 1 :=
    Subtype.ext (norm_coboundary e he (R.repr c) u a hu)
  rw [h, one_pow]

end Transporters

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie
open Nonstandard Langlands.Ngo.Nonstandard
open scoped CategoryTheory.MonObj

namespace GeometricLie

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K] [IsSepClosure F K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (x : Space M)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (j : T.toGrp ⟶ M)
    (hj : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j)
    (R : LieClassPoints (Points K M) (extend K M x))
    [Finite (RationalClasses (Points K M) (extend K M x))]

theorem classInvariant_pow (c : RationalClasses (Points K M) (extend K M x)) :
    classInvariant K M x j hj R c ^ classModulus K M x R = 1 :=
  R.invariant_pow (centralizerEquiv K M x j hj).toMonoidHom (centralizerEquiv_smul K M x j hj)
    (finite_galois_orbit K M) (GaloisPoint.conjugate_isLocallyConstant F K M) c

theorem classWeight_pow (d : TorusH1 F K T ≃* TorusClasses F K T)
    (κ : fixedDual (torusAction F K T)) (c : RationalClasses (Points K M) (extend K M x)) :
    classWeight K M x j hj R d κ c ^ classModulus K M x R = 1 := by
  rw [classWeight_eq, ← Units.val_pow_eq_pow_val, ← _root_.map_pow, ← _root_.map_pow,
    classInvariant_pow, _root_.map_one, _root_.map_one]
  rfl

end GeometricLie

namespace LocalLieFamily.OrdinaryChart
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {X : ToralPoint D (SeparableClosure F)}
    {B : U.OrdinaryChart b X} {w : (U.family.data b).C → ℂ} {χ : D.Y → ℂ}

/-- A degree congruent to one for the class descent period fixes every
ordinary character value in the chart. -/
theorem Evaluates.pow_eq_of_modEq (hw : B.Evaluates w χ) {n : ℕ}
    (hn : n ≡ 1 [MOD U.scalarPeriod b]) (c : (U.family.data b).C) : w c ^ n = w c := by
  obtain ⟨κ, rfl, -⟩ := hw
  let := (U.orbit b).finite
  unfold scalarPeriod at hn
  have h : B.character κ c ^ classModulus (SeparableClosure F) C.M (U.y b) (U.orbit b).A = 1 :=
    classWeight_pow (SeparableClosure F) C.M (U.y b) B.j B.hj (U.orbit b).A B.d κ⁻¹ c
  exact (pow_eq_pow_of_modEq (hn.of_dvd (dvd_mul_left _ _)) h).trans (pow_one _)

end LocalLieFamily.OrdinaryChart
end Weighted
end Langlands.Endoscopy
