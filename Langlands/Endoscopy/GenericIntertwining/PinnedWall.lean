import Langlands.Endoscopy.GenericIntertwining.IntervalTests
import Langlands.Endoscopy.GenericIntertwining.PinnedChart
import Langlands.Endoscopy.GenericIntertwining.ResidualOperator

/-! # Change of pinning on an outward chamber step -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining.PairAssembly.WeylWeights

open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable MeasureTheory Whittaker

universe u v
variable {G : Type*} [Group G] [TopologicalSpace G] {D P : Parabolic G} {w : Lift D P}
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {x : PairAssembly.{u,v} F E m} {d : Direction m} {l : List (Root m)}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    (W : x.WeylWeights w d l k ι η) (Q R : LeviParabolic D.M)

/-- One sign per newly crossed reduced root, from its base field. -/
def fieldSign : ℂˣ :=
  ((W.edgeFields Q R).map fun r => InversionField.sign.{u,v} F E W.ω r.baseField).prod

/-- All separating weights enter the determinant. Their exponents
are already built into `wallGamma`. -/
def detSign : ℂˣ :=
  ∏ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
    GradedPair.det F E W.ω ⟨1, by decide, W.pair β, W.cont β⟩

def wallPinning : ℂˣ := W.detSign Q R / W.fieldSign Q R

/-- The right side of (S1′) in the Artin model for this step. -/
def conjugateGamma (z : ℂ) : ℂ :=
  (((W.edgeFields Q R).map (RankOneFields.factor x.oppositeLambda)).prod : ℂˣ).val⁻¹ *
    W.wallGamma W.constants.conventions.opposite Q R z

/-- The right side of (S2′) in the same model. -/
def mixedGamma (z : ℂ) : ℂ :=
  (((W.edgeFields Q R).map (RankOneFields.factor x.lam)).prod : ℂˣ).val⁻¹ *
    W.wallGamma W.constants.conventions.opposite Q R z

theorem opposite_fields :
    ((W.edgeFields Q R).map (RankOneFields.factor x.oppositeLambda)).prod =
      W.fieldSign Q R * ((W.edgeFields Q R).map (RankOneFields.factor x.lam)).prod :=
  InversionField.weyl_conjugate F E x.e x.ε x.system x.ψ x.μ x.ν W.ω W.neg
    { W.line with roots := W.edgeFields Q R }

theorem opposite_weights (z : ℂ) :
    W.wallGamma W.constants.conventions.opposite Q R z =
      (W.detSign Q R : ℂ) * W.wallGamma W.constants.conventions Q R z := by
  rw [detSign, Units.coe_prod, wallGamma, wallGamma, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β _ => ?_
  let b : GradedPair.{u,v} F E := ⟨1, by decide, W.pair β, W.cont β⟩
  have h := GradedPair.grade_opposite F E x.e x.ε x.system x.ψ x.μ W.Φ W.ω W.neg b
    (blockExponent W.wt β (W.twist z))
  simp only [GradedPair.grade, ShahidiGrade.eval, b, Nat.cast_one, one_mul] at h
  exact h

theorem conjugateGamma_eq (z : ℂ) :
    W.conjugateGamma Q R z =
      (W.wallPinning Q R : ℂ) * W.scaledGamma Q R (W.edgeFields Q R) z := by
  rw [conjugateGamma, W.opposite_fields, W.opposite_weights, scaledGamma, wallPinning,
    Units.val_mul, Units.val_div_eq_div_val, div_eq_mul_inv, mul_inv]
  ac_rfl

theorem mixedGamma_eq (z : ℂ) :
    W.mixedGamma Q R z = (W.fieldSign Q R : ℂ) * W.conjugateGamma Q R z := by
  rw [mixedGamma, conjugateGamma, W.opposite_fields, Units.val_mul, mul_inv, ← mul_assoc,
    ← mul_assoc, mul_inv_cancel₀ (W.fieldSign Q R).ne_zero, one_mul]

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Realize the two tests in a Weyl model, specifying the change of
representative and its inducing action. No integral identity is a field. -/
structure WallChart (W : x.WeylWeights w d l k ι η) (Q R : LeviParabolic D.M)
    (ρ : Representation ℂ D.M V) (u : Module.Dual ℂ (Q.toParabolic.sections ρ))
    (v : Module.Dual ℂ (R.toParabolic.sections ρ)) where
  B : Parabolic G
  e : Lift Q.toParabolic B
  carries : e.Transports R B.toLevi
  c : CentralShift Q.toParabolic
  scalar : c.ActsBy ρ (W.wallPinning Q R)
  U : Subgroup G
  χ : U →* ℂˣ
  Ω : functionals U χ (Q.toParabolic.ind ρ)
  Λ : functionals U χ (B.ind (e.act ρ))
  source : Ω.val = u
  target : Λ.val.comp (carries.left ρ 1).toLinearMap = v

namespace WallChart

variable {W Q R} {ρ : Representation ℂ D.M V} {u : Module.Dual ℂ (Q.toParabolic.sections ρ)}
    {v : Module.Dual ℂ (R.toParabolic.sections ρ)} (a : W.WallChart Q R ρ u v)
    (J : SameLeviFamily D.M ρ)

def original : a.e.Segment a.χ V :=
  ⟨ρ, a.carries.normalized ρ 1 (J Q R), a.Ω, a.Λ⟩

def shifted : (a.c.shifted a.e).Segment a.χ V :=
  a.c.segment a.e (a.original J) (a.c.conjugator.untranslate a.e ρ (a.original J).J)

private theorem realizes_transport {B : Parabolic G} (e : Lift Q.toParabolic B)
    (t : e.Transports R B.toLevi)
    [MeasurableSpace (WeylQuotient Q.N R.N 1)] [BorelSpace (WeylQuotient Q.N R.N 1)]
    [MeasurableSpace e.domain] [BorelSpace e.domain]
    {ν : Measure (WeylQuotient Q.N R.N 1)} {μ : Measure e.domain}
    (h : Q.Realizes R ρ ν (J Q R)) (hm : MeasurePreserving t.quotient ν μ) :
    e.Realizes ρ μ (t.normalized ρ 1 (J Q R)) := by
  have he : R = e.pullback := t.inj e.transports_pullback
  subst R
  exact e.realizes_normalizedOperator_one ρ (L := J) hm h

/-- Both Weyl integrals are constructed from the one same-Levi integral.
The two quotient masses are compared in opposite directions. -/
theorem integrals [MeasurableSpace (WeylQuotient Q.N R.N 1)]
    [BorelSpace (WeylQuotient Q.N R.N 1)] [MeasurableSpace a.e.domain] [BorelSpace a.e.domain]
    [MeasurableSpace (a.c.shifted a.e).domain] [BorelSpace (a.c.shifted a.e).domain]
    {ν : Measure (WeylQuotient Q.N R.N 1)} {μ : Measure a.e.domain}
    {ξ : Measure (a.c.shifted a.e).domain}
    (h : Q.Realizes R ρ ν (J Q R)) (hm : MeasurePreserving a.carries.quotient ν μ)
    (hp : MeasurePreserving (a.c.conjugator.quotient a.e) ξ μ) :
    a.e.Realizes ρ μ (a.original J).J ∧
      (a.c.shifted a.e).Realizes (a.c.conjugator.toLift.act ρ) ξ (a.shifted J).J := by
  have ht := realizes_transport J a.e a.carries h hm
  exact ⟨ht, a.c.conjugator.realizes_untranslate a.e ρ hp ht⟩

theorem shifted_source (f : Q.toParabolic.sections ρ) :
    (a.shifted J).source.val (a.c.conjugator.left ρ f) = (W.wallPinning Q R : ℂ) * u f := by
  change a.Ω.val (Q.toParabolic.map (a.c.identify ρ) (a.c.conjugator.left ρ f)) = _
  rw [a.c.map_left a.scalar, map_smul, smul_eq_mul, a.source]

theorem shifted_target (f : Q.toParabolic.sections ρ) :
    (a.shifted J).target.val ((a.shifted J).J (a.c.conjugator.left ρ f)) = v (J Q R f) := by
  change a.Λ.val (a.c.conjugator.translate a.e ρ
    (a.c.conjugator.untranslate a.e ρ (a.carries.normalized ρ 1 (J Q R))) f) = _
  rw [a.c.conjugator.translate_untranslate a.e ρ]
  exact DFunLike.congr_fun a.target (J Q R f)

/-- Equivalence of the two functional equations, including at a zero of
the gamma product. Only the invertible central action is cancelled. -/
theorem coefficient_iff (z : ℂ) :
    (a.shifted J).Coefficient (W.conjugateGamma Q R z) ↔
      ∀ f, W.scaledGamma Q R (W.edgeFields Q R) z * v (J Q R f) = u f := by
  constructor
  · intro h f
    have he := h (a.c.conjugator.left ρ f)
    rw [a.shifted_target, a.shifted_source, W.conjugateGamma_eq, mul_assoc] at he
    exact mul_left_cancel₀ (W.wallPinning Q R).ne_zero he
  · intro h g
    let f := (a.c.conjugator.left ρ).symm g
    have he : a.c.conjugator.left ρ f = g := (a.c.conjugator.left ρ).apply_symm_apply g
    rw [← he, a.shifted_target, a.shifted_source, W.conjugateGamma_eq, mul_assoc, h f]

theorem mixed_iff (z : ℂ) (hu : ∃ f, u f ≠ 0)
    (h : (a.shifted J).Coefficient (W.conjugateGamma Q R z)) :
    (a.shifted J).Coefficient (W.mixedGamma Q R z) ↔ W.fieldSign Q R = 1 := by
  rw [W.mixedGamma_eq]
  constructor
  · intro hm
    obtain ⟨f, hf⟩ := hu
    have he := hm (a.c.conjugator.left ρ f)
    rw [mul_assoc, h (a.c.conjugator.left ρ f), a.shifted_source] at he
    exact Units.ext (mul_right_cancel₀ (mul_ne_zero (W.wallPinning Q R).ne_zero hf)
      (he.trans (one_mul _).symm))
  · intro he
    rw [he, Units.val_one, one_mul]
    exact h

end WallChart
end Langlands.Endoscopy.GenericIntertwining.PairAssembly.WeylWeights
