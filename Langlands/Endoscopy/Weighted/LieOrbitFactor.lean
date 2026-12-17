import Langlands.Endoscopy.LocalDuality.AbelianH1
import Langlands.Endoscopy.StableOrbit.Orbital
import Langlands.Endoscopy.StableOrbit.ParametrizationProof
import Mathlib.GroupTheory.Subgroup.Center

/-! # The Lie factor on a single matching stable class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open StableOrbit TwistedConjugacy LocalDuality

universe u v w z

/-- Choices for the transfer factor on a stable class, including a value at
its base point and the character in the left transporter convention. -/
structure LieOrbitFactor {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (S : Type v) [Group S] [MulDistribMulAction Γ S]
    {V : Type w} [MulAction Γ V] [MulAction S V] [SMulDistribClass Γ S V]
    (x : MulAction.fixedPoints Γ V) (A : Type z) [CommGroup A] [MulDistribMulAction Γ A] where
  h : ∀ g : S, IsLocallyConstant (fun σ : Γ => σ • g)
  e : isotropy S x ≃* A
  he : ∀ (σ : Γ) a, e (σ • a) = σ • e a
  χ : LocallyConstantH1 Γ A →* ℂˣ
  base : ℂˣ

namespace LieOrbitFactor

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  {S : Type v} [Group S] [MulDistribMulAction Γ S]
  {V : Type w} [MulAction Γ V] [MulAction S V] [SMulDistribClass Γ S V]
  {x : MulAction.fixedPoints Γ V} {A : Type z} [CommGroup A] [MulDistribMulAction Γ A]
  (d : LieOrbitFactor S x A)

/-- The relative invariant transported to the commutative coefficient group. -/
def classOf (g : Transporter S x) : LocallyConstantH1 Γ A :=
  mapContinuousH1 d.e.toMonoidHom d.he (invariant S x d.h g)

/-- The transfer factor in the chosen normalization, before extension by zero. -/
def value (g : Transporter S x) : ℂˣ := d.base * d.χ (d.classOf g)

theorem classOf_eq {g g' : Transporter S x}
    (h : rationalClass S x g = rationalClass S x g') : d.classOf g = d.classOf g' := by
  obtain ⟨p, hp⟩ := parametrization Γ S V x d.h
  have he : invariant S x d.h g = invariant S x d.h g' := by
    apply Subtype.ext
    exact (hp g).symm.trans (by rw [h]; exact hp g')
  exact congrArg (mapContinuousH1 d.e.toMonoidHom d.he) he

private def transporter (y : RationalPoint S x) : Transporter S x :=
  ⟨y.property.1.choose, by
    have he : y.property.1.choose • x.val = y.val := y.property.1.choose_spec
    rw [he]; exact y.property.2⟩

/-- On the rational points of the matching orbit the factor is a unit. -/
def atPoint (y : RationalPoint S x) : ℂˣ := d.value (transporter y)

theorem atPoint_smul (g : Transporter S x) :
    d.atPoint ⟨g.val • x.val, ⟨g.val, rfl⟩, g.property⟩ = d.value g := by
  let y : RationalPoint S x := ⟨g.val • x.val, ⟨g.val, rfl⟩, g.property⟩
  have h : rationalClass S x (transporter y) = rationalClass S x g := by
    apply Quotient.sound
    refine ⟨1, ?_⟩
    change (1 : fixedGroup Γ S) • (g.val • x.val) = (transporter y).val • x.val
    rw [one_smul]
    exact y.property.1.choose_spec.symm
  exact congrArg (fun c => d.base * d.χ c) (d.classOf_eq h)

/-- The complex factor on the ambient space, extended by zero. -/
def factor (y : V) : ℂ := by
  classical
  exact if hy : y ∈ MulAction.orbit S x.val ∩ MulAction.fixedPoints Γ V then
    (d.atPoint ⟨y, hy⟩ : ℂ) else 0

theorem factor_smul (g : Transporter S x) : d.factor (g.val • x.val) = (d.value g : ℂ) := by
  rw [factor, dite_eq_left (show g.val • x.val ∈ MulAction.orbit S x.val ∩
    MulAction.fixedPoints Γ V from ⟨⟨g.val, rfl⟩, g.property⟩), d.atPoint_smul g]

theorem factor_ne_zero {y : V} : d.factor y ≠ 0 ↔
    y ∈ MulAction.orbit S x.val ∩ MulAction.fixedPoints Γ V := by
  unfold factor
  split <;> simp_all

theorem factor_base : d.factor x.val = (d.base : ℂ) := by
  let g : Transporter S x := ⟨1, by rw [one_smul]; exact x.property⟩
  have h : d.classOf g = 1 := by
    apply Subtype.ext
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    funext σ
    change d.e ((transporterCocycle S x g).val σ) = 1
    rw [show (transporterCocycle S x g).val σ = 1 by
      apply Subtype.ext
      change (1 : S)⁻¹ * (σ • (1 : S)) = 1
      simp, map_one]
  have e := d.factor_smul g
  rw [value, h, map_one, mul_one, show g.val = 1 from rfl, one_smul] at e
  exact e

/-- Geometric lifts of rational adjoint elements. -/
def adjointLifts (Γ : Type u) (S : Type v) [Group Γ] [Group S] [MulDistribMulAction Γ S] :
    Subgroup S where
  carrier := {t | ∀ σ : Γ, t⁻¹ * (σ • t) ∈ Subgroup.center S}
  one_mem' := by intro σ; simp
  mul_mem' := by
    intro a b ha hb σ
    have he : (a * b)⁻¹ * (σ • (a * b)) = (a⁻¹ * (σ • a)) * (b⁻¹ * (σ • b)) := by
      rw [mul_inv_rev, smul_mul', mul_assoc, ← mul_assoc a⁻¹, ← mul_assoc,
        Subgroup.mem_center_iff.mp (ha σ), mul_assoc]
    rw [he]
    exact (Subgroup.center S).mul_mem (ha σ) (hb σ)
  inv_mem' := by
    intro a ha σ
    have he : a⁻¹⁻¹ * (σ • a⁻¹) = (a⁻¹ * (σ • a))⁻¹ := by
      rw [smul_inv', ← mul_inv_rev, inv_inj]
      have e := Subgroup.mem_center_iff.mp (ha σ) a
      rw [← mul_assoc, mul_inv_cancel, one_mul] at e
      exact mul_inv_eq_iff_eq_mul.mpr e
    rw [he]
    exact (Subgroup.center S).inv_mem (ha σ)

variable (hc : Subgroup.center S ≤ isotropy S x)

/-- A rational adjoint element acts on all transporters by left multiplication. -/
def translate (hc : Subgroup.center S ≤ isotropy S x) (t : adjointLifts Γ S)
    (g : Transporter S x) : Transporter S x := by
  refine ⟨t.val * g.val, ?_⟩
  intro σ
  have hs : (t.val⁻¹ * (σ • t.val)) • x.val = x.val := hc (t.property σ)
  have he : (σ • t.val) * g.val = (t.val * g.val) * (t.val⁻¹ * (σ • t.val)) := by
    rw [mul_assoc, Subgroup.mem_center_iff.mp (t.property σ), ← mul_assoc,
      mul_inv_cancel_left]
  rw [mul_smul, smul_distrib_smul, g.property σ, ← mul_smul, he, mul_smul, hs, mul_smul]

def liftTransporter (hc : Subgroup.center S ≤ isotropy S x) (t : adjointLifts Γ S) :
    Transporter S x := translate hc t ⟨1, by rw [one_smul]; exact x.property⟩

omit [TopologicalSpace Γ] in
@[simp] theorem liftTransporter_val (t : adjointLifts Γ S) :
    (liftTransporter hc t).val = t.val := mul_one _

theorem classOf_translate (t : adjointLifts Γ S) (g : Transporter S x) :
    d.classOf (translate hc t g) = d.classOf (liftTransporter hc t) * d.classOf g := by
  apply Subtype.ext
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  change d.e ((transporterCocycle S x (translate hc t g)).val σ) =
    d.e ((transporterCocycle S x (liftTransporter hc t)).val σ) *
    d.e ((transporterCocycle S x g).val σ)
  rw [← map_mul]
  apply congrArg d.e
  apply Subtype.ext
  change (t.val * g.val)⁻¹ * (σ • (t.val * g.val)) =
    ((liftTransporter hc t).val⁻¹ * (σ • (liftTransporter hc t).val)) *
    (g.val⁻¹ * (σ • g.val))
  rw [liftTransporter_val, mul_inv_rev, smul_mul', mul_assoc, ← mul_assoc t.val⁻¹,
    ← mul_assoc, Subgroup.mem_center_iff.mp (t.property σ), mul_assoc]

/-- Character of the rational adjoint action, evaluated on geometric lifts. -/
def adjointCharacter (hc : Subgroup.center S ≤ isotropy S x) : adjointLifts Γ S →* ℂˣ :=
  MonoidHom.mk' (fun t => d.χ (d.classOf (liftTransporter hc t))) (by
    intro t u
    have e : liftTransporter hc (t * u) = translate hc t (liftTransporter hc u) := by
      apply Subtype.ext
      rw [liftTransporter_val]
      change t.val * u.val = t.val * (liftTransporter hc u).val
      rw [liftTransporter_val]
    rw [e, d.classOf_translate, map_mul])

theorem factor_translate (t : adjointLifts Γ S) (g : Transporter S x) :
    d.factor (t.val • (g.val • x.val)) =
      (d.adjointCharacter hc t : ℂ) * d.factor (g.val • x.val) := by
  rw [← mul_smul, show t.val * g.val = (translate hc t g).val from rfl,
    d.factor_smul, d.factor_smul, value, value, d.classOf_translate, map_mul]
  change ((d.base * (d.χ _ * d.χ _) : ℂˣ) : ℂ) = (d.χ _ : ℂ) * ((d.base * d.χ _ : ℂˣ) : ℂ)
  rw [mul_left_comm, Units.val_mul]

/-- This includes points outside the matching class. -/
theorem factor_adjoint (t : adjointLifts Γ S) (y : V) :
    d.factor (t.val • y) = (d.adjointCharacter hc t : ℂ) * d.factor y := by
  by_cases hy : y ∈ MulAction.orbit S x.val ∩ MulAction.fixedPoints Γ V
  · obtain ⟨⟨g, rfl⟩, hg⟩ := hy
    exact d.factor_translate hc t ⟨g, hg⟩
  have ht : t.val • y ∉ MulAction.orbit S x.val ∩ MulAction.fixedPoints Γ V := by
    rintro ⟨⟨g, he⟩, hg⟩
    have eg : g • x.val = t.val • y := he
    let u := translate hc t⁻¹ ⟨g, eg.symm ▸ hg⟩
    have hu : u.val • x.val = y := by
      change (t.val⁻¹ * g) • x.val = y
      rw [mul_smul, eg, inv_smul_smul]
    exact hy ⟨⟨u.val, hu⟩, hu ▸ u.property⟩
  rw [not_ne_iff.mp (mt d.factor_ne_zero.mp ht), not_ne_iff.mp (mt d.factor_ne_zero.mp hy),
    mul_zero]

/-- In particular the character is independent of the geometric lift in a
fixed adjoint fibre, since central elements fix the base point. -/
theorem adjointCharacter_eq (t u : adjointLifts Γ S) (h : u.val⁻¹ * t.val ∈ Subgroup.center S) :
    d.adjointCharacter hc t = d.adjointCharacter hc u := by
  have he : t.val • x.val = u.val • x.val := by
    have hs : (u.val⁻¹ * t.val) • x.val = x.val := hc h
    rw [mul_smul, inv_smul_eq_iff] at hs
    exact hs
  apply Units.ext
  apply mul_right_cancel₀ (show d.factor x.val ≠ 0 by rw [d.factor_base]; exact d.base.ne_zero)
  rw [← d.factor_adjoint, ← d.factor_adjoint, he]

end LieOrbitFactor
end Langlands.Endoscopy.Weighted
