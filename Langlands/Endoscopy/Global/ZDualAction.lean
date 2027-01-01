import Langlands.Endoscopy.Global.KernelCharacter
import Langlands.Endoscopy.TwistedTransferFactor.ZParameter
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapNaturality

/-! # Intertwining lifts in a dual inclusion -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Data Langlands.Endoscopy.TwistedTransferFactor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Global.ZDual

section Lifts

variable {W : Type} [Group W] {L : MatrixLGroup W} {σ : W} {x y : ComplexGL L.n}

theorem div_mem_dual (hx : (x, σ) ∈ L.group) (hy : (y, σ) ∈ L.group) :
    x * y⁻¹ ∈ L.dual := by
  have h := L.group.mul_mem hx (L.group.inv_mem hy)
  change (x * y⁻¹, σ * σ⁻¹) ∈ L.group at h
  rw [mul_inv_cancel] at h
  exact h

theorem mul_mem_over (hx : x ∈ L.dual) (hy : (y, σ) ∈ L.group) :
    (x * y, σ) ∈ L.group := by
  have h := L.group.mul_mem (show (x, (1 : W)) ∈ L.group from hx) hy
  change (x * y, 1 * σ) ∈ L.group at h
  rwa [one_mul] at h

theorem normalizes_dual (hx : (x, σ) ∈ L.group) :
    x ∈ Subgroup.normalizer (L.dual : Set _) := by
  intro y
  constructor
  · intro hy
    have h := L.group.mul_mem (L.group.mul_mem hx (show (y, (1 : W)) ∈ L.group from hy))
      (L.group.inv_mem hx)
    change (x * y * x⁻¹, σ * 1 * σ⁻¹) ∈ L.group at h
    rw [mul_one, mul_inv_cancel] at h
    exact h
  · intro hy
    have h := L.group.mul_mem (L.group.mul_mem (L.group.inv_mem hx)
      (show (x * y * x⁻¹, (1 : W)) ∈ L.group from hy)) hx
    change (x⁻¹ * (x * y * x⁻¹) * x, σ⁻¹ * 1 * σ) ∈ L.group at h
    rw [← mul_assoc x⁻¹, inv_mul_cancel_left, inv_mul_cancel_right, mul_one, inv_mul_cancel] at h
    exact h

end Lifts

variable {F : Type} [Field F] [NumberField F]
local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

section Tori

variable {G G₁ : GroupScheme (Spec (CommRingCat.of F))}
  {L L₁ : MatrixLGroup (Field.absoluteGaloisGroup F)}

def torusTwist (a : Choice F G) (σ : Γ) (x : TorusDualPoints a) : TorusDualPoints a :=
  x.comp (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative

omit [NumberField F] in
theorem torusTwist_inv (a : Choice F G) (σ : Γ) (x : TorusDualPoints a) :
    torusTwist a σ (torusTwist a σ⁻¹ x) = x := by
  refine MonoidHom.ext fun ν => ?_
  change x (Multiplicative.ofAdd (torusAction a (σ⁻¹)⁻¹
    (torusAction a σ⁻¹ ν.toAdd))) = x ν
  rw [inv_inv, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

omit [NumberField F] in
theorem normalizes_embed (M : DualModel F G L) (a : Choice F G) (σ : Γ)
    (g : ComplexGL L.n) (hg : ∀ z, g * M.embed a z * g⁻¹ = M.embed a (torusTwist a σ z)) :
    g ∈ Subgroup.normalizer ((M.embed a).range : Set _) := by
  intro y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, (hg z).symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨torusTwist a σ⁻¹ z, (MulAut.conj g).injective ?_⟩
    rw [MulAut.conj_apply, hg, torusTwist_inv, hz]
    rfl

omit [NumberField F] in
theorem torusTwist_pullback (a : Choice F G₁) (b : Choice F G) (r : a.torus ⟶ b.torus)
    (σ : Γ) (z : TorusDualPoints b) :
    torusTwist a σ (dualPullback a b
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map r) z) =
    dualPullback a b ((CommGroupScheme.baseChange (algebraBaseMap F K)).map r)
      (torusTwist b σ z) := by
  refine MonoidHom.ext fun ν => ?_
  exact congrArg (fun y => z (Multiplicative.ofAdd y))
    (a.cocharacter_galois_naturality b K r σ⁻¹ ν.toAdd).symm

/-- An inclusion on the dual groups intertwines the Galois actions if every
lift in the larger L-group acts on the image through a lift in the smaller one. -/
def Intertwines (L L₁ : MatrixLGroup Γ) (i : L.dual →* ComplexGL L₁.n) : Prop :=
  ∀ σ : Γ, ∀ y, (y, σ) ∈ L₁.group → ∃ x, (x, σ) ∈ L.group ∧
    ∀ h k : L.dual, x * h.val * x⁻¹ = k.val → y * i h * y⁻¹ = i k

omit [NumberField F] in
/-- A lift acting in prescribed torus coordinates suffices. The ambiguity in
the larger dual group is a product of a central element and an included one. -/
theorem intertwines_of_tori (M : DualModel F G L) (M₁ : DualModel F G₁ L₁)
    (a : Choice F G₁) (b : Choice F G) (r : a.torus ⟶ b.torus)
    (i : L.dual →* ComplexGL L₁.n) (hi : i.range ≤ L₁.dual)
    (hgen : ∀ y ∈ L₁.dual, ∃ (c : Data.center L₁) (h : L.dual), y = c.val * i h)
    (hact : ∀ (g : ComplexGL L.n) (g₁ : ComplexGL L₁.n),
      g ∈ Subgroup.normalizer (L.dual : Set _) →
      g ∈ Subgroup.normalizer ((M.embed b).range : Set _) →
      g₁ ∈ Subgroup.normalizer (L₁.dual : Set _) →
      g₁ ∈ Subgroup.normalizer ((M₁.embed a).range : Set _) →
      (∀ z, ∃ z', g * M.embed b z * g⁻¹ = M.embed b z' ∧
        g₁ * M₁.embed a (dualPullback a b
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).map r) z) * g₁⁻¹ =
          M₁.embed a (dualPullback a b
            ((CommGroupScheme.baseChange (algebraBaseMap F K)).map r) z')) →
      ∃ t : L.dual, ∀ h k : L.dual, g * h.val * g⁻¹ = k.val →
        g₁ * i h * g₁⁻¹ = i (t * k * t⁻¹)) :
    Intertwines L L₁ i := by
  intro σ y hy
  obtain ⟨g, hg, hb⟩ := (M.isDual b).2.2.2.2.2 σ
  obtain ⟨g₁, hg₁, ha⟩ := (M₁.isDual a).2.2.2.2.2 σ
  have hn := normalizes_dual (L := L) hg
  obtain ⟨t, ht⟩ := hact g g₁ hn (normalizes_embed M b σ g hb)
    (normalizes_dual (L := L₁) hg₁) (normalizes_embed M₁ a σ g₁ ha) (by
      intro z
      refine ⟨torusTwist b σ z, hb z, ?_⟩
      rw [ha]
      exact congrArg (M₁.embed a) (torusTwist_pullback a b r σ z))
  obtain ⟨c, u, hcu⟩ := hgen _ (div_mem_dual (L := L₁) hy hg₁)
  have ey : y = c.val * i u * g₁ := by rw [← hcu, inv_mul_cancel_right]
  refine ⟨(u * t).val * g, mul_mem_over (L := L) (u * t).property hg, fun h k hk => ?_⟩
  let k' : L.dual := ⟨g * h.val * g⁻¹, (hn h.val).mp h.property⟩
  have ek : k = u * (t * k' * t⁻¹) * u⁻¹ := by
    apply Subtype.ext
    rw [← hk]
    change u.val * t.val * g * h.val * (u.val * t.val * g)⁻¹ =
      u.val * (t.val * (g * h.val * g⁻¹) * t.val⁻¹) * u.val⁻¹
    group
  have hcent : c.val * i k * c.val⁻¹ = i k := by
    rw [← Subgroup.mem_centralizer_iff.mp c.property.2 (i k) (hi ⟨k, rfl⟩), mul_inv_cancel_right]
  calc
    y * i h * y⁻¹ =
        c.val * (i u * (g₁ * i h * g₁⁻¹) * (i u)⁻¹) * c.val⁻¹ := by rw [ey]; group
    _ = c.val * i k * c.val⁻¹ := by
      rw [ht h k' rfl, ek, ← map_inv i, ← map_mul i, ← map_mul i]
    _ = i k := hcent

end Tori

variable {S : Setting F} {D : S.Datum} (R : Realization D)

/-- Each particular Galois lift acts on the old kernel as some element of
the endoscopic datum over a specified Weil lift. -/
theorem datum_lift (w : S.W) (g : ComplexGL S.L.n)
    (hg : (g, S.projection w) ∈ R.galoisGroup) :
    ∃ x : D.datum.group, ZPair.source D.datum x = w ∧
      ∀ y ∈ R.galoisL.dual, let v : ComplexGL S.L.n := x.val.1
        v * y * v⁻¹ = g * y * g⁻¹ := by
  obtain ⟨p, -, hp⟩ := D.datum.split
  change S.W →* ComplexGL S.L.n × S.W at p
  obtain ⟨a, ha, b, hb, hconj⟩ := R.outer (p w) (hp w).1
  have hw : (p w).2 = w := (hp w).2
  rw [hw] at ha
  have hb' : b ∈ R.galoisL.dual := R.dual_eq.symm ▸ hb
  have hab : (a * b, S.projection w) ∈ R.galoisL.group := by
    have h := R.galoisL.group.mul_mem ha (show (b, (1 : Γ)) ∈ R.galoisL.group from hb')
    simpa only [Prod.mk_mul_mk, mul_one] using h
  let u := g * (a * b)⁻¹
  have hu : u ∈ D.datum.dual := R.dual_eq ▸ div_mem_dual (L := R.galoisL) hg hab
  refine ⟨⟨(u, (1 : S.W)) * p w, D.datum.group.mul_mem hu (hp w).1⟩, ?_, fun y hy => ?_⟩
  · change 1 * (p w).2 = w
    rw [one_mul, hw]
  · change u * (p w).1 * y * (u * (p w).1)⁻¹ = _
    calc
      _ = u * ((p w).1 * y * (p w).1⁻¹) * u⁻¹ := by group
      _ = _ := by
        have hpconj : (p w).1 * y * (p w).1⁻¹ = a * b * y * (a * b)⁻¹ :=
          hconj y (R.dual_eq ▸ hy)
        rw [hpconj]
        dsimp [u]
        group

end Langlands.Endoscopy.Global.ZDual
