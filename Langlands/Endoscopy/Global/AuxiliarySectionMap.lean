import Langlands.Endoscopy.Global.KernelCharacter
import Mathlib.Tactic.Group

/-! # Extending a map of dual groups by compatible sections -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor (cocharacterMap)

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

universe u v

/-- A homomorphism on the identity fibres which intertwines the conjugation
actions of two specified sections. -/
structure SectionMap {Γ : Type u} [Group Γ] (A B : MatrixLGroup Γ)
    (s : Γ →* ComplexGL A.n) (t : Γ →* ComplexGL B.n) where
  hom : A.dual →* B.dual
  source : ∀ σ, (s σ, σ) ∈ A.group
  target : ∀ σ, (t σ, σ) ∈ B.group
  equivariant : ∀ σ (x y : A.dual), s σ * x.val * (s σ)⁻¹ = y.val →
    t σ * (hom x).val * (t σ)⁻¹ = (hom y).val

namespace SectionMap

variable {Γ : Type u} [Group Γ] {A B : MatrixLGroup Γ}
  {s : Γ →* ComplexGL A.n} {t : Γ →* ComplexGL B.n}
  (d : SectionMap A B s t) {W : Type v} [Group W] (q : W →* Γ)

/-- Include an element of the Galois dual group in the Weil pullback. -/
def includeFibre (A : MatrixLGroup Γ) (x : A.dual) : (A.weilPullback q).group :=
  ⟨(x.val, 1), by
    change (x.val, q 1) ∈ A.group
    rw [map_one]
    exact x.property⟩

/-- The factor in the dual group obtained by removing the section on the right. -/
def part (x : (A.weilPullback q).group) : A.dual :=
  ⟨x.val.1 * (s (q x.val.2))⁻¹, by
    have h := A.group.mul_mem (show (x.val.1, q x.val.2) ∈ A.group from x.property)
      (A.group.inv_mem (d.source (q x.val.2)))
    change (x.val.1 * (s (q x.val.2))⁻¹, q x.val.2 * (q x.val.2)⁻¹) ∈ A.group at h
    rw [mul_inv_cancel] at h
    exact h⟩

theorem factor (x : (A.weilPullback q).group) :
    includeFibre q A (d.part q x) * ⟨(s (q x.val.2), x.val.2), d.source _⟩ = x := by
  apply Subtype.ext
  apply Prod.ext
  · exact inv_mul_cancel_right _ _
  · exact one_mul _

private theorem mul_formula (x y : (A.weilPullback q).group) :
    (d.hom (d.part q (x * y))).val * t (q (x.val.2 * y.val.2)) =
      (d.hom (d.part q x)).val * t (q x.val.2) *
        ((d.hom (d.part q y)).val * t (q y.val.2)) := by
  have h := d.equivariant (q x.val.2) (d.part q y)
      ((d.part q x)⁻¹ * d.part q (x * y)) (by
    change _ * (y.val.1 * (s (q y.val.2))⁻¹) * _ =
      (x.val.1 * (s (q x.val.2))⁻¹)⁻¹ *
        (x.val.1 * y.val.1 * (s (q (x.val.2 * y.val.2)))⁻¹)
    rw [map_mul, map_mul]
    group)
  rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv] at h
  rw [map_mul, map_mul, inv_mul_eq_iff_eq_mul.mp h.symm]
  group

/-- Extend the dual homomorphism over `W` by carrying the source section
to the target section. -/
def extend : (A.weilPullback q).group →* (B.weilPullback q).group where
  toFun x := ⟨((d.hom (d.part q x)).val * t (q x.val.2), x.val.2), by
    have h := B.group.mul_mem (show ((d.hom (d.part q x)).val, 1) ∈ B.group from
      (d.hom (d.part q x)).property) (d.target (q x.val.2))
    change ((d.hom (d.part q x)).val * t (q x.val.2), 1 * q x.val.2) ∈ B.group at h
    rwa [one_mul] at h⟩
  map_one' := by
    have h : d.part q 1 = 1 := by
      apply Subtype.ext
      change (1 : ComplexGL A.n) * (s (q 1))⁻¹ = 1
      simp
    apply Subtype.ext
    apply Prod.ext
    · change (d.hom (d.part q 1)).val * t (q 1) = 1
      simp [h]
    · rfl
  map_mul' x y := Subtype.ext (Prod.ext (d.mul_formula q x y) rfl)

theorem over_apply (x : (A.weilPullback q).group) : (d.extend q x).val.2 = x.val.2 :=
  rfl

theorem extend_fibre (x : A.dual) :
    d.extend q (includeFibre q A x) = includeFibre q B (d.hom x) := by
  have h : d.part q (includeFibre q A x) = x := by
    apply Subtype.ext
    change x.val * (s (q 1))⁻¹ = x.val
    simp
  apply Subtype.ext
  apply Prod.ext
  · change (d.hom (d.part q (includeFibre q A x))).val * t (q 1) = _
    rw [h, map_one, map_one, mul_one]
    rfl
  · rfl

theorem extend_section (w : W) :
    d.extend q ⟨(s (q w), w), d.source _⟩ = ⟨(t (q w), w), d.target _⟩ := by
  have h : d.part q ⟨(s (q w), w), d.source _⟩ = 1 := Subtype.ext (mul_inv_cancel _)
  apply Subtype.ext
  apply Prod.ext
  · change (d.hom (d.part q ⟨(s (q w), w), d.source _⟩)).val * t (q w) = t (q w)
    simp [h]
  · rfl

theorem unique (j : (A.weilPullback q).group →* (B.weilPullback q).group)
    (h₁ : ∀ x, j (includeFibre q A x) = includeFibre q B (d.hom x))
    (h₂ : ∀ w, j ⟨(s (q w), w), d.source _⟩ = ⟨(t (q w), w), d.target _⟩) :
    j = d.extend q := by
  apply MonoidHom.ext
  intro x
  rw [← d.factor q x, map_mul, map_mul, h₁, h₂, d.extend_fibre, d.extend_section]

theorem injective (hi : Function.Injective d.hom) : Function.Injective (d.extend q) := by
  intro x y h
  have hw : x.val.2 = y.val.2 := congrArg (fun z => z.val.2) h
  have he : (d.hom (d.part q x)).val * t (q x.val.2) =
      (d.hom (d.part q y)).val * t (q y.val.2) := congrArg (fun z => z.val.1) h
  rw [hw] at he
  have hp : d.part q x = d.part q y := hi (Subtype.ext (mul_right_cancel he))
  exact (d.factor q x).symm.trans (by rw [hp, hw]; exact d.factor q y)

theorem continuous [TopologicalSpace Γ] [TopologicalSpace W] (hq : Continuous q)
    (hs : Continuous s) (ht : Continuous t) (hd : Continuous d.hom) :
    Continuous (d.extend q) := by
  have h₁ : Continuous fun x : (A.weilPullback q).group => x.val.1 :=
    continuous_subtype_val.fst
  have h₂ : Continuous fun x : (A.weilPullback q).group => x.val.2 :=
    continuous_subtype_val.snd
  have hp : Continuous (d.part q) :=
    (h₁.mul (hs.comp (hq.comp h₂)).inv).subtype_mk _
  exact (((continuous_subtype_val.comp (hd.comp hp)).mul (ht.comp (hq.comp h₂))).prodMk
    h₂).subtype_mk _

section Projection

open scoped CategoryTheory.MonObj

variable {F : Type} [Field F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  {T U : CommGroupScheme (Spec (CommRingCat.of F))}
  {e : T.toGrp ⟶ G} {f : U.toGrp ⟶ H}
  {L J : MatrixLGroup (Field.absoluteGaloisGroup F)}
  {M : DualModel F G L} {N : DualModel F H J}
  {a : Field.absoluteGaloisGroup F →* ComplexGL L.n}
  {b : Field.absoluteGaloisGroup F →* ComplexGL J.n}
  {V : Type} [Group V] [TopologicalSpace V] {p : V →* Field.absoluteGaloisGroup F}

/-- For two projections normalized on the specified sections, it suffices to
check compatibility with the kernel map on the dual group. -/
theorem restriction (m : SectionMap L J a b)
    (P : CentralDualProjection p M e) (Q : CentralDualProjection p N f) (k : U ⟶ T)
    (ha : ∀ w, P.map ⟨(a (p w), w), m.source _⟩ = 1)
    (hb : ∀ w, Q.map ⟨(b (p w), w), m.target _⟩ = 1)
    (h : ∀ y, Q.map (includeFibre p J (m.hom y)) =
      (P.map (includeFibre p L y)).comp
        (cocharacterMap F (AlgebraicClosure F) k).toMultiplicative)
    (x : (L.weilPullback p).group) :
    Q.map (m.extend p x) =
      (P.map x).comp (cocharacterMap F (AlgebraicClosure F) k).toMultiplicative := by
  rw [← m.factor p x, map_mul, m.extend_fibre, m.extend_section, Q.cocycle, P.cocycle,
    ha, hb, h]
  rfl

end Projection

end SectionMap

end Langlands.Endoscopy.Global
