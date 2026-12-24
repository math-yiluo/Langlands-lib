import Langlands.Endoscopy.GenericIntertwining.ArchimedeanExchangePullback
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanHalfModulus

/-! Rational weights of the enlarged Levi and the two component formulas. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive Langlands.AlgebraicGeometry.PointTopology GroupScheme
attribute [local instance] archPointTopology
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v z d l
variable {K : Type l} [RCLike K] (M : GroupScheme (Spec (CommRingCat.of K))) [IsAffine M.X.left]
  {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type z} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {S : RealReductiveGroup A H} {R : RealReductiveGroup A G} {c : Component H G}
  {P Q : ParabolicPair S} (r : c.Realized S R)
  (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup)
  (f : r.fullLevi P hp →ₜ* rationalPoints M)
  (lam : ℂ ⊗[ℤ] rationalCharacters M)
local notation "C" => r.leviCharts P hp
namespace Realized

/-- Restrict the point homomorphism of the enlarged Levi to the special Levi. -/
def specialPoints : P.leviSubgroup →ₜ* rationalPoints M where
  toMonoidHom := f.toMonoidHom.comp (C).inc
  continuous_toFun := f.continuous.comp (C).embedding.continuous

/-- Smooth twist attached to rational characters of the full Levi. -/
def fullParameter : ℂ ⊗[ℤ] rationalCharacters M →ₗ[ℂ] P.ComplexDual :=
  archParameter M (r.specialPoints M hp f)

theorem height_epsilon : archHeight M (f (C).ε) = 1 := by
  have h : archHeight M (f (C).ε) * archHeight M (f (C).ε) = 1 := by
    rw [← map_mul, ← map_mul, (C).square, map_one, map_one]
  apply Multiplicative.toAdd.injective
  apply AddMonoidHom.ext
  intro χ
  have hχ := congrArg
    (fun y : Multiplicative (rationalCharacters M →+ ℝ) => Multiplicative.toAdd y χ) h
  change (archHeight M (f (C).ε)).toAdd χ + (archHeight M (f (C).ε)).toAdd χ = (0 : ℝ) at hχ
  change (archHeight M (f (C).ε)).toAdd χ = 0
  linarith

theorem pairing_chart (b : Bool) (x : P.leviSubgroup) :
    archPairing M (f ((C).chart b x)) lam = r.fullParameter M hp f lam (P.splitCoord x) := by
  rw [fullParameter, archParameter_splitCoord]
  cases b
  · rfl
  · change archPairing M (f ((C).ε * (C).inc x)) lam = archPairing M (f ((C).inc x)) lam
    rw [archPairing, archPairing, map_mul, map_mul, r.height_epsilon M hp f, one_mul]

theorem parameter_fixed : (r.selfOuter P hp).parameter (r.fullParameter M hp f lam) =
    r.fullParameter M hp f lam := by
  apply DFunLike.ext
  intro X
  rw [Outer.parameter_apply]
  conv_lhs => arg 2; rw [← P.splitCoord_splitPartExp ((r.selfOuter P hp).split X)]
  conv_rhs => arg 2; rw [← P.splitCoord_splitPartExp X]
  rw [← r.pairing_chart M hp f lam false, ← r.pairing_chart M hp f lam false,
    ← r.reflect_split P hp]
  change archPairing M (f ((C).inc ((C).τ _))) lam = archPairing M (f ((C).inc _)) lam
  simp only [(C).conj, archPairing, map_mul f, map_mul (archHeight M),
    r.height_epsilon M hp f, one_mul, mul_one]

variable (π : HilbertRepresentation.{z,d} (r.fullLevi P hp))

/-- Normalized covariance for either sign of the Levi, before any decomposition
of the restricted coefficient or separation of its central characters. -/
theorem full_covariance (F : r.fullSections P hp π (r.fullParameter M hp f lam))
    (g : G) (b : Bool) (y : P.leviSubgroup) (n : P.coverN (MonoidHom.id H)) :
    F.val (g * (((C).chart b y) : G) * c.inc n) =
      ((halfModulus P y : ℂ) * Complex.exp (archPairing M (f ((C).chart b y)) lam))⁻¹ •
        π.action ((C).chart b y)⁻¹ (F.val g) := by
  rw [r.pairing_chart M hp f lam, halfModulus_eq, Complex.ofReal_exp,
    mul_comm (Complex.exp _), ← Complex.exp_add, ← Complex.exp_neg]
  have h (q : G) : F.val (q * c.inc y * c.inc n) =
      Complex.exp (-(r.fullParameter M hp f lam (P.splitCoord y) + (P.rho (P.splitCoord y) : ℂ))) •
        π.action ((C).inc y)⁻¹ (F.val q) := by
    obtain ⟨a,x,rfl⟩ := c.exists_chart q
    let m : P.leviSubgroup := ⟨P.zeroLeviPart y, (P.zeroLeviPart y).property.1⟩
    have hm : m * P.splitPartExp (P.splitCoord y) = y :=
      Subtype.ext (P.zeroLeviPart_mul_splitPartExp y)
    have hy := (F.property.1 a).2 x (P.zeroLeviPart y) (P.splitCoord y) n
    rw [P.coverA_id, ← P.coe_splitPartExp, mul_assoc x,
      P.zeroLeviPart_mul_splitPartExp, Function.comp_apply, c.chart_mul, c.chart_mul,
      P.splitPartExp_neg] at hy
    have hi : ((C).inc y)⁻¹ =
        (C).inc (P.splitPartExp (P.splitCoord y))⁻¹ * (C).inc m⁻¹ := by
      rw [← map_mul, ← mul_inv_rev, hm, map_inv]
    rw [hi, map_mul]
    exact hy
  cases b
  · exact h g
  · change F.val (g * (c.ε * c.inc y) * c.inc n) =
      _ • π.action ((C).ε * (C).inc y)⁻¹ (F.val g)
    rw [← mul_assoc, h, F.property.2 g (π.action (C).ε) rfl, mul_inv_rev,
      show (C).ε⁻¹ = (C).ε from (eq_inv_of_mul_eq_one_left (C).square).symm, map_mul]
    rfl

/-- The ambient smooth normalized induction law with a rational twist is
equivalent to the two chart conditions and the reflection relation. -/
theorem mem_fullSections_iff (F : G → π.Space) :
    F ∈ r.fullSections P hp π (r.fullParameter M hp f lam) ↔
      IsSmoothAlong (R.coverOneParameter (MonoidHom.id G)) F ∧
      ∀ (g : G) (b : Bool) (y : P.leviSubgroup) (n : P.coverN (MonoidHom.id H)),
        F (g * (((C).chart b y) : G) * c.inc n) =
          ((halfModulus P y : ℂ) * Complex.exp (archPairing M (f ((C).chart b y)) lam))⁻¹ •
            π.action ((C).chart b y)⁻¹ (F g) := by
  rw [← r.smooth_iff F, c.smooth_iff]
  constructor
  · intro h
    exact ⟨fun b => (h.1 b).1, r.full_covariance M hp f lam π ⟨F,h⟩⟩
  rintro ⟨hs,h⟩
  simp only [r.pairing_chart M hp f lam, halfModulus_eq, Complex.ofReal_exp] at h
  refine ⟨fun a => ⟨hs a, ?_⟩, ?_⟩
  · intro x m X n
    let u : P.leviSubgroup := ⟨m, (P.coverMIdHom m).property.1⟩
    have hy := h (c.chart a x) false (u * P.splitPartExp X) n
    rw [P.splitCoord_mul_splitPartExp (m := u) (P.coverMIdHom m).property,
      mul_comm (Complex.exp _), ← Complex.exp_add, ← Complex.exp_neg, chart,
      map_mul, mul_inv_rev, ← map_inv, ← map_inv, map_mul π.action] at hy
    rw [Function.comp_apply, Function.comp_apply, c.chart_mul, c.chart_mul, c.chart_mul,
      P.coverA_id, ← P.coe_splitPartExp, P.splitPartExp_neg, mul_assoc (c.chart a x)]
    exact hy
  · intro g B hB
    obtain rfl := Option.mem_some_iff.mp hB
    have he := h g true 1 1
    rw [P.splitCoord_of_mem (m := 1) P.zeroLeviSubgroup.one_mem,
      map_zero, map_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul, inv_one,
      one_smul, show (C).chart true 1 = (C).ε by simp [chart],
      Subgroup.coe_one, map_one, mul_one,
      show (C).ε⁻¹ = (C).ε from (eq_inv_of_mul_eq_one_left (C).square).symm] at he
    exact he

end Realized

namespace WeylReflection
variable {w : WeylLift P Q} (t : WeylReflection c w)
  (hq : c.ε ∈ (r.inclusion.ambient Q).parabolicSubgroup)
  (hw : P.splitPart.map (S.ad w.rep) = Q.splitPart)

def pullFullPoints (b : Bool) : r.fullLevi Q hq →ₜ* rationalPoints M where
  toMonoidHom := f.toMonoidHom.comp (t.pullLevi r hp hq hw b).toMulEquiv.toMonoidHom
  continuous_toFun := f.continuous.comp (t.pullLevi r hp hq hw b).continuous

theorem pull_fullParameter (b : Bool) :
    r.fullParameter M hq (t.pullFullPoints M r hp f hq hw b) lam =
      t.pullParameter b (r.fullParameter M hp f lam) := by
  apply DFunLike.ext
  intro X
  let Y := if b then t.source.split (w.split X) else w.split X
  have he : t.pullParameter b (r.fullParameter M hp f lam) X = r.fullParameter M hp f lam Y := by
    cases b <;> rfl
  rw [he]
  conv_lhs => arg 2; rw [← Q.splitCoord_splitPartExp X]
  conv_rhs => arg 2; rw [← P.splitCoord_splitPartExp Y]
  rw [← r.pairing_chart M hq _ lam false, ← r.pairing_chart M hp _ lam false]
  change archPairing M (f (t.pullLevi r hp hq hw b ((r.leviCharts Q hq).inc (Q.splitPartExp X)))) lam = _
  rw [t.pull_inc, t.pull_exp]
  rfl

end WeylReflection
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
