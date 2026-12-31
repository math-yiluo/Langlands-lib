import Langlands.Stabilization.Geometric.Descent.ClassProjection
import Langlands.Stabilization.Geometric.Descent.PairWeight

/-! # The two stabilizer orders in the simultaneous class sum -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

open SimultaneousClass

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {f : RawInvariant χ S} {b : ↥(atLabel q e K) → ℂ}

/-- Contribution of a class with scalar `x` before either stabilizer division. -/
def SimultaneousClass.term (c : SimultaneousClass q S K) (x : ℂ) : ℂ :=
  c.weight * x / ((c.unitOrder : ℂ) * (c.componentOrder : ℂ))

theorem SimultaneousClass.term_eq (c : SimultaneousClass q S K) (x : ℂ) :
    c.term x = (c.unitOrder : ℂ)⁻¹ * (c.weight * (c.componentOrder : ℂ)⁻¹ * x) := by
  rw [term, div_eq_mul_inv, mul_inv_rev]
  ac_rfl

namespace RawInvariant

/-- The scalar in the role of the unipotent factor in (2.4), expressed
in the orbital basis and required to work for every representative. -/
def ClassFactors (f : RawInvariant χ S) (b : ↥(atLabel q e K) → ℂ) : Prop :=
  ∀ (y : InvariantRow A) (he : y.label = e) (hm : y.rep.pair.Meets S (K y.rep.i)),
    let c := ofRow (q := q) y he hm
    f y.rep y.measure * (y.ratio : ℂ) = c.val.weight * (c.val.componentOrder : ℂ)⁻¹ * b c

namespace ClassFactors

variable (hb : f.ClassFactors b)

include hb

theorem classValues : f.ClassValues (fun c : ↥(atLabel q e K) =>
    c.val.weight * (c.val.componentOrder : ℂ)⁻¹ * b c) := fun y he hm => (hb y he hm).symm

theorem vanishes (y : InvariantRow A) (he : y.label = e)
    (hm : y.rep.pair.Meets S (K y.rep.i))
    (hw : invariantWeight (G.component y.rep.i).reductive S (K y.rep.i) y.rep.s = 0) :
    f y.rep y.measure = 0 := by
  have h := hb y he hm
  change (ofRow (q := q) y he hm).val.weight = 0 at hw
  apply mul_right_cancel₀ y.ratio.ne_zero
  rw [h, hw, zero_mul, zero_mul, zero_mul]

theorem eq_of_ne_zero {b' : ↥(atLabel q e K) → ℂ} (hb' : f.ClassFactors b')
    (hm : Measured q e K) (c : ↥(atLabel q e K)) (hw : c.val.weight ≠ 0) : b c = b' c := by
  apply mul_left_cancel₀ (mul_ne_zero hw (inv_ne_zero c.val.componentOrder_ne_zero))
  exact congrFun (hb.classValues.unique hb'.classValues hm) c

theorem term_eq {a : ↥(atLabel q e K) → ℂ} (ha : f.ClassValues a) (hm : Measured q e K)
    (c : ↥(atLabel q e K)) : c.val.term (b c) = (c.val.unitOrder : ℂ)⁻¹ * a c := by
  rw [SimultaneousClass.term_eq, ha.unique hb.classValues hm]

theorem projection_iff (hf : (atLabel q e K).Finite) (hm : Measured q e K) :
    f.Projection C e K ↔ C.aEll e = ∑ᶠ c : ↥(atLabel q e K), c.val.term (b c) := by
  rw [projection_iff_classes]
  constructor
  · intro hp
    obtain ⟨a, ha, hs⟩ := hp.sum
    exact hs.trans (congrArg finsum (funext (hb.term_eq ha hm))).symm
  · intro hs
    exact ⟨hf, hm, hb.vanishes, _, hb.classValues,
      hs.trans (congrArg finsum (funext (hb.term_eq hb.classValues hm)))⟩

end ClassFactors

/-- Any projection gives factors, with the freedom at zero weight fixed by zero. -/
theorem Projection.exists_classFactors (hp : f.Projection C e K) :
    ∃ b : ↥(atLabel q e K) → ℂ, f.ClassFactors b ∧ ∀ c, c.val.weight = 0 → b c = 0 := by
  have h := projection_iff_classes.mp hp
  obtain ⟨a, ha, _⟩ := h.sum
  have hz (c : ↥(atLabel q e K)) (hw : c.val.weight = 0) : a c = 0 := by
    obtain ⟨y, he, hm, hy⟩ := h.measured c
    have hc : ofRow (q := q) y he hm = c := Subtype.ext hy
    rw [← hc] at hw ⊢
    rw [ha y he hm, h.vanishes y he hm hw, zero_mul]
  refine ⟨fun c => (c.val.componentOrder : ℂ) * a c, ?_,
    fun c hw => by simp only [hz c hw, mul_zero]⟩
  intro y he hm
  let c := ofRow (q := q) y he hm
  rw [← ha y he hm]
  change a c = c.val.weight * (c.val.componentOrder : ℂ)⁻¹ * ((c.val.componentOrder : ℂ) * a c)
  by_cases hw : c.val.weight = 0
  · rw [hz c hw, mul_zero, mul_zero]
  rw [weight_eq_one_of_ne_zero hw, one_mul, inv_mul_cancel_left₀ c.val.componentOrder_ne_zero]

theorem projection_iff_factors : f.Projection C e K ↔
    (atLabel q e K).Finite ∧ Measured q e K ∧
    ∃ b : ↥(atLabel q e K) → ℂ, f.ClassFactors b ∧
      C.aEll e = ∑ᶠ c : ↥(atLabel q e K), c.val.term (b c) := by
  constructor
  · intro hp
    have h := projection_iff_classes.mp hp
    obtain ⟨b, hb, _⟩ := hp.exists_classFactors
    exact ⟨h.finite, h.measured, b, hb, (hb.projection_iff h.finite h.measured).mp hp⟩
  · rintro ⟨hf, hm, b, hb, hs⟩
    exact (hb.projection_iff hf hm).mpr hs

theorem projection_iff_factors_of_good (hK : ∀ i, HyperspecialOutside S (K i))
    (hu : FiniteFactors q e K) : f.Projection C e K ↔
    (project '' atLabel q e K).Finite ∧ Measured q e K ∧
    ∃ b : ↥(atLabel q e K) → ℂ, f.ClassFactors b ∧
      C.aEll e = ∑ᶠ c : ↥(atLabel q e K), c.val.term (b c) := by
  rw [projection_iff_factors, finite_iff_project hK hu]

end RawInvariant

end Langlands.Stabilization.Geometric.Descent
