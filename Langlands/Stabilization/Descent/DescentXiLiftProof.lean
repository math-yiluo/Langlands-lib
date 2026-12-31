import Langlands.Stabilization.Descent.DescentXiLift

/-! # Exactness on the two component groups of an auxiliary extension -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy

namespace DescentXiLift

private theorem factor {A B E : Type} [Group A] [Group B] [Group E]
    (p : A →* B) (hp : Function.Surjective p) (f : A →* E) (h : p.ker ≤ f.ker) :
    ∃ g : B →* E, ∀ x, g (p x) = f x := by
  let e := QuotientGroup.quotientKerEquivOfSurjective p hp
  let l := QuotientGroup.lift p.ker f h
  refine ⟨l.comp e.symm.toMonoidHom, fun x => ?_⟩
  change l (e.symm (e (QuotientGroup.mk x))) = f x
  rw [e.symm_apply_apply]
  rfl

variable {Γ U Q Q₁ C X : Type} [Group Γ] [Group U] [Group Q] [Group Q₁]
  [CommGroup C] [MulDistribMulAction Γ U] [MulDistribMulAction Γ C]
  [MulDistribMulAction Γ Q] [MulDistribMulAction Γ Q₁]
  [MulAction Γ X] [MulAction U X] [MulAction C X]
  (D : DescentXiLift Γ U Q Q₁ C X)

private theorem inclusion : ∃ i : Q₁ →* Q, Function.Injective i ∧
    (∀ x, i (D.π₁ x) = D.π x.val) ∧ (∀ (σ : Γ) x, i (σ • x) = σ • i x) := by
  let f := D.π.comp (MulAction.stabilizer U D.e).subtype
  have hk : D.π₁.ker = f.ker := D.kernel
  obtain ⟨i, hi⟩ := factor D.π₁ D.onto₁ f hk.le
  refine ⟨i, ?_, hi, ?_⟩
  · intro x y h
    obtain ⟨u, rfl⟩ := D.onto₁ x
    obtain ⟨v, rfl⟩ := D.onto₁ y
    rw [hi, hi] at h
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, hk,
      MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact h
  · intro σ x
    obtain ⟨u, rfl⟩ := D.onto₁ x
    have hu : u.val • D.e = D.e := u.property
    have hv : (σ • u.val) • D.e = D.e := by
      simpa only [D.conjugate, D.rational] using congrArg (fun a => σ • a) hu
    let v : MulAction.stabilizer U D.e := ⟨σ • u.val, hv⟩
    rw [← D.equivariant₁ σ u v rfl, hi, hi]
    exact D.equivariant σ u.val

private theorem displacement [SMulCommClass U C X] : ∃ d : Q →* C,
    (∀ x, x • D.e = d (D.π x) • D.e) ∧ (∀ (σ : Γ) q, d (σ • q) = σ • d q) := by
  let c := fun x => (D.translate x).choose
  have hc (x : U) : x • D.e = c x • D.e := (D.translate x).choose_spec.1
  have hu (x : U) (b : C) : x • D.e = b • D.e → b = c x := (D.translate x).choose_spec.2 b
  let f : U →* C := {
    toFun := c
    map_one' := (hu 1 1 (by simp)).symm
    map_mul' := fun x y => by
      apply Eq.symm
      apply hu
      rw [mul_smul, hc y, smul_comm x (c y), hc x, mul_comm (c x), mul_smul] }
  have hk : D.π.ker ≤ f.ker := by
    intro x hx
    have he : x • D.e = D.e := D.connected hx
    exact (hu x 1 (by rw [he, one_smul])).symm
  obtain ⟨d, hd⟩ := factor D.π D.onto f hk
  refine ⟨d, fun x => by rw [hd]; exact hc x, ?_⟩
  intro σ q
  obtain ⟨x, rfl⟩ := D.onto q
  rw [← D.equivariant, hd, hd]
  refine (hu (σ • x) (σ • c x) ?_).symm
  simpa only [D.conjugate, D.central, D.rational] using congrArg (fun a => σ • a) (hc x)

private theorem count [Finite Q] (i : Q₁ →* Q) (hi : Function.Injective i) (d : Q →* C)
    (hk : (fixedGroup Γ Q₁).map i = fixedGroup Γ Q ⊓ d.ker)
    (hr : ((fixedGroup Γ Q).map d : Set C) = D.stableFix) :
    D.stableFix.Finite ∧
    Nat.card D.stableFix * Nat.card (fixedGroup Γ Q₁) = Nat.card (fixedGroup Γ Q) := by
  let p := (fixedGroup Γ Q).subtype
  let r := d.comp p
  have he : (r.range : Set C) = D.stableFix := by
    rw [show r = d.comp p from rfl, MonoidHom.range_comp, show p.range = fixedGroup Γ Q by
      exact Subgroup.range_subtype _]
    exact hr
  have hm : r.ker.map p = (fixedGroup Γ Q₁).map i := by
    rw [hk]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hx, hd⟩
      exact ⟨⟨x,hx⟩, hd, rfl⟩
  have hc : Nat.card r.ker = Nat.card (fixedGroup Γ Q₁) := by
    rw [← Subgroup.card_map_of_injective (show Function.Injective p from Subtype.val_injective),
      hm, Subgroup.card_map_of_injective hi]
  rw [← he]
  refine ⟨Set.finite_range (fun x => r x), ?_⟩
  rw [← hc, mul_comm]
  exact Subgroup.card_ker_mul_card_range r

end DescentXiLift

open DescentXiLift

theorem descentXiLift : DescentXiLiftStatement := by
  intro Γ U Q Q₁ C X _ _ _ _ _ _ _ _ _ _ _ _ _ _ D
  obtain ⟨i, hi, hiπ, hiσ⟩ := inclusion D
  obtain ⟨d, hdπ, hdσ⟩ := displacement D
  have hk : i.range = d.ker := by
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := D.onto₁ z
      rw [hiπ, MonoidHom.mem_ker]
      exact (D.translate x.val).unique (hdπ x.val) (by rw [one_smul]; exact x.property)
    · obtain ⟨x, rfl⟩ := D.onto q
      intro hx
      have he : x • D.e = D.e := by rw [hdπ, MonoidHom.mem_ker.mp hx, one_smul]
      exact ⟨D.π₁ ⟨x, he⟩, hiπ _⟩
  have hf : (fixedGroup Γ Q₁).map i = fixedGroup Γ Q ⊓ d.ker := by
    rw [← hk]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun σ => (hiσ σ x).symm.trans (congrArg i (hx σ)), x, rfl⟩
    · rintro ⟨hq, x, rfl⟩
      exact ⟨x, fun σ => hi ((hiσ σ x).trans (hq σ)), rfl⟩
  have hfix (x : U) : D.π x ∈ fixedGroup Γ Q ↔ ∀ σ : Γ, x⁻¹ * (σ • x) ∈ D.π.ker := by
    change (∀ σ : Γ, σ • D.π x = D.π x) ↔ _
    apply forall_congr'
    intro σ
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, D.equivariant, eq_comm]
  have hr : ((fixedGroup Γ Q).map d : Set C) = D.stableFix := by
    ext c
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨fun σ => (hdσ σ q).symm.trans (congrArg d (hq σ)), ?_⟩
      obtain ⟨x, rfl⟩ := D.onto q
      exact ⟨x, hdπ x, (hfix x).mp hq⟩
    · rintro ⟨_, x, hx, hσ⟩
      exact ⟨D.π x, (hfix x).mpr hσ, (D.translate x).unique (hdπ x) hx⟩
  exact ⟨⟨i, d, hi, hiπ, hdπ, hiσ, hdσ, hk, hf, hr⟩, count D i hi d hf hr⟩

end Langlands.Stabilization.Descent
