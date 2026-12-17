import Langlands.Endoscopy.Weighted.LieOrbitFactor

/-! # Comparing two lifts in a central enlargement -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open StableOrbit TwistedConjugacy LocalDuality LieOrbitFactor

universe u v w z r s t l m

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  {S : Type v} [Group S] [MulDistribMulAction Γ S]
  {V : Type w} [MulAction Γ V] [MulAction S V] [SMulDistribClass Γ S V]
  {x : MulAction.fixedPoints Γ V} {A : Type z} [CommGroup A] [MulDistribMulAction Γ A]
  (d : LieOrbitFactor S x A) (hc : Subgroup.center S ≤ isotropy S x)

/-- Geometric points of the pinned and centralizer tori in a central enlargement.
`P₀` maps into `S`, while `A` identifies with the stabilizer of `x` by `d.e`.
Both extended tori have quotient `C`, covered by the common centre `Z`. -/
structure LieAuxiliaryTori (P₀ : Type r) (P : Type s) (B : Type t) (Z : Type l) (C : Type m)
    [CommGroup P₀] [CommGroup P] [CommGroup B] [CommGroup Z] [CommGroup C]
    [MulDistribMulAction Γ P₀] [MulDistribMulAction Γ P]
    [MulDistribMulAction Γ B] [MulDistribMulAction Γ Z] where
  pin : P₀ →* S
  pinEquivariant : ∀ (σ : Γ) a, pin (σ • a) = σ • pin a
  i : P₀ →* P
  j : A →* B
  jInjective : Function.Injective j
  iEquivariant : ∀ (σ : Γ) a, i (σ • a) = σ • i a
  jEquivariant : ∀ (σ : Γ) a, j (σ • a) = σ • j a
  p : P →* C
  q : B →* C
  pKernel : p.ker = i.range
  qKernel : q.ker = j.range
  zp : Z →* P
  zq : Z →* B
  zpEquivariant : ∀ (σ : Γ) a, zp (σ • a) = σ • zp a
  zqEquivariant : ∀ (σ : Γ) a, zq (σ • a) = σ • zq a
  common : ∀ z, p (zp z) = q (zq z)
  cover : Function.Surjective (p.comp zp)
  centre : ∀ a z, i a = zp z → ∃ h : pin a ∈ Subgroup.center S,
    j (d.e ⟨pin a, hc h⟩) = zq z

namespace LieAuxiliaryTori

variable {P₀ : Type r} {P : Type s} {B : Type t} {Z : Type l} {C : Type m}
  [CommGroup P₀] [CommGroup P] [CommGroup B] [CommGroup Z] [CommGroup C]
  [MulDistribMulAction Γ P₀] [MulDistribMulAction Γ P]
  [MulDistribMulAction Γ B] [MulDistribMulAction Γ Z]
  (D : LieAuxiliaryTori d hc P₀ P B Z C)

/-- Geometric lifts of adjoint points coming from the subgroup `U` of the
extended pinned torus. The central adjustment need not be rational. -/
def pinImage (U : Subgroup P) : Subgroup S where
  carrier := {t | ∃ a z, D.pin a = t ∧ D.i a * D.zp z ∈ U}
  one_mem' := ⟨1, 1, map_one _, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, z, rfl, ha⟩ ⟨b, y, rfl, hb⟩
    refine ⟨a * b, z * y, map_mul _ _ _, ?_⟩
    rw [map_mul, map_mul, mul_mul_mul_comm]
    exact U.mul_mem ha hb
  inv_mem' := by
    rintro _ ⟨a, z, rfl, ha⟩
    refine ⟨a⁻¹, z⁻¹, map_inv _ _, ?_⟩
    rw [map_inv, map_inv, ← mul_inv]
    exact U.inv_mem ha

variable {d hc}

/-- A pinned fixed point and any lift in the other torus of the same quotient
point give the adjoint class represented by the inverse defect in that torus. -/
theorem exists_adjointCocycle (U : Subgroup P) (a : P) (b : B)
    (ha : ∀ σ : Γ, σ • a = a) (hu : a ∈ U) (he : D.p a = D.q b) :
    ∃ t : adjointLifts Γ S, t.val ∈ D.pinImage d hc U ∧
      ∃ c : Cocycle Γ A, ∃ h : IsLocallyConstant c.val,
        (∀ σ : Γ, D.j (c.val σ) = b / (σ • b)) ∧
        d.adjointCharacter hc t = d.χ (lcClass c h) := by
  obtain ⟨z, hz⟩ := D.cover (D.p a)
  change D.p (D.zp z) = D.p a at hz
  have h₁ : a / D.zp z ∈ D.i.range := by
    rw [← D.pKernel, MonoidHom.mem_ker, map_div, hz, div_self']
  have h₂ : b / D.zq z ∈ D.j.range := by
    rw [← D.qKernel, MonoidHom.mem_ker, map_div, ← D.common, hz, he, div_self']
  obtain ⟨r, hr⟩ := h₁
  obtain ⟨w, hw⟩ := h₂
  have hzσ (σ : Γ) : D.i (r⁻¹ * (σ • r)) = D.zp (z / (σ • z)) := by
    rw [map_mul, map_inv, D.iEquivariant, hr, smul_div', ha, map_div, D.zpEquivariant]
    simp only [div_eq_mul_inv]
    group
  have ht (σ : Γ) : (D.pin r)⁻¹ * (σ • D.pin r) ∈ Subgroup.center S := by
    rw [← D.pinEquivariant, ← map_inv, ← map_mul]
    exact (D.centre _ _ (hzσ σ)).choose
  let t : adjointLifts Γ S := ⟨D.pin r, ht⟩
  refine ⟨t, ⟨r, z, rfl, ?_⟩, ?_⟩
  · rwa [hr, div_mul_cancel]
  let v := d.e.symm w
  let g : Transporter S x := ⟨t.val * v.val⁻¹, by
    rw [mul_smul, show v.val⁻¹ • x.val = x.val from (isotropy S x).inv_mem v.property,
      ← liftTransporter_val hc t]
    exact (liftTransporter hc t).property⟩
  have hg : rationalClass S x (liftTransporter hc t) = rationalClass S x g := by
    have hy : (liftTransporter hc t).val • x.val = g.val • x.val := by
      change _ = (t.val * v.val⁻¹) • x.val
      rw [liftTransporter_val, mul_smul, show v.val⁻¹ • x.val = x.val from
        (isotropy S x).inv_mem v.property]
    exact congrArg (Quotient.mk _) (Subtype.ext hy :
      (⟨_, ⟨_, rfl⟩, (liftTransporter hc t).property⟩ : RationalPoint S x) =
        ⟨_, ⟨_, rfl⟩, g.property⟩)
  let c := mapCocycle d.e.toMonoidHom d.he (transporterCocycle S x g)
  have hl : IsLocallyConstant (transporterCocycle S x g).val :=
    IsLocallyConstant.desc _ Subtype.val ((d.h g.val).comp (fun y => g.val⁻¹ * y))
      Subtype.val_injective
  refine ⟨c, hl.comp d.e, ?_, congrArg d.χ (d.classOf_eq hg)⟩
  intro σ
  obtain ⟨hh, hδ⟩ := D.centre _ _ (hzσ σ)
  let δ : isotropy S x := ⟨D.pin (r⁻¹ * (σ • r)), hc hh⟩
  have hcoc : c.val σ = d.e (v * δ * (σ • v)⁻¹) := by
    apply congrArg d.e
    apply Subtype.ext
    change (D.pin r * v.val⁻¹)⁻¹ * (σ • (D.pin r * v.val⁻¹)) =
      v.val * D.pin (r⁻¹ * (σ • r)) * (σ • v.val)⁻¹
    rw [map_mul, map_inv, D.pinEquivariant, smul_mul', smul_inv']
    group
  change D.j (d.e δ) = _ at hδ
  simp only [hcoc, map_mul, map_inv, d.he, show d.e v = w from d.e.apply_symm_apply w,
    D.jEquivariant, hδ, hw, smul_div', map_div, D.zqEquivariant]
  simp only [div_eq_mul_inv]
  group

end LieAuxiliaryTori
end Langlands.Endoscopy.Weighted
