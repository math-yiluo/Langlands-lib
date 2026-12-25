import Langlands.Stabilization.Ordinary.Local.FrobeniusDetection
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Group

/-! # A dense kernel test and an orbitwise coboundary -/

open Langlands.Endoscopy.TwistedConjugacy

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

private theorem neutral_iff {G A : Type*} [Group G] [Group A] [MulDistribMulAction G A]
    (z : Cocycle G A) :
    Quotient.mk (cohomologySetoid G A) z = neutral G A ↔
      ∃ a : A, ∀ g, z.val g = a⁻¹ * (g • a) := by
  rw [eq_comm, neutral, Quotient.eq]
  change (∃ a : A, ∀ g : G, z.val g = a⁻¹ * 1 * (g • a)) ↔ _
  simp only [mul_one]

section Descent

variable {W Γ A : Type*} [Group W] [Group Γ] [CommGroup A]
  [MulDistribMulAction W A] [MulDistribMulAction Γ A]
  (π : W →* Γ) (hπ : Function.Surjective π)
  (ha : ∀ g : W, ∀ a : A, g • a = π g • a)

include ha in
private theorem trivialOnKernel [TopologicalSpace W] [IsTopologicalGroup W]
    [TopologicalSpace A] [T2Space A] (S : Set π.ker)
    (hd : Dense ((Subgroup.closure S ⊔ commutator π.ker : Subgroup π.ker) : Set π.ker))
    (z : Cocycle W A) (hz : Continuous z.val)
    (hs : ∀ g ∈ S, ∃ a : A, z.val g.val = a⁻¹ * (g.val • a)) :
    ∀ g ∈ π.ker, z.val g = 1 := by
  have hn (g : π.ker) (a : A) : g.val • a = a := by
    rw [ha, MonoidHom.mem_ker.mp g.property, one_smul]
  let f : π.ker →* A := MonoidHom.mk' (fun g : π.ker => z.val g.val) (by
    intro x y
    rw [Subgroup.coe_mul, z.property, hn])
  have hS : Subgroup.closure S ≤ f.ker := by
    apply (Subgroup.closure_le f.ker).mpr
    intro g hg
    obtain ⟨a, e⟩ := hs g hg
    change z.val g.val = 1
    rw [e, hn, inv_mul_cancel]
  have hle : Subgroup.closure S ⊔ commutator π.ker ≤ f.ker :=
    sup_le hS (Abelianization.commutator_subset_ker f)
  have hc : IsClosed (f.ker : Set π.ker) :=
    isClosed_eq (hz.comp continuous_subtype_val) continuous_const
  intro g hg
  exact closure_minimal (show _ ⊆ (f.ker : Set π.ker) from hle) hc (hd ⟨g, hg⟩)

include hπ ha in
private theorem descendCocycle (z : Cocycle W A) (hz : ∀ g ∈ π.ker, z.val g = 1) :
    ∃! d : Cocycle Γ A, (∀ g, d.val (π g) = z.val g) ∧
      (Quotient.mk (cohomologySetoid Γ A) d = neutral Γ A ↔
        Quotient.mk (cohomologySetoid W A) z = neutral W A) := by
  choose s hs using hπ
  have e (g : W) : z.val (s (π g)) = z.val g := by
    have h : g⁻¹ * s (π g) ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]
    calc
      _ = z.val (g * (g⁻¹ * s (π g))) := by rw [mul_inv_cancel_left]
      _ = _ := by rw [z.property, hz _ h, smul_one, mul_one]
  let d : Cocycle Γ A := ⟨fun g => z.val (s g), by
    intro g h
    have t := e (s g * s h)
    rwa [map_mul, hs, hs, z.property, ha, hs] at t⟩
  refine ⟨d, ⟨e, ?_⟩, ?_⟩
  · rw [neutral_iff, neutral_iff]
    constructor
    · rintro ⟨a, h⟩
      exact ⟨a, fun g => by rw [← e g, ha]; exact h (π g)⟩
    · rintro ⟨a, h⟩
      refine ⟨a, fun g => ?_⟩
      change z.val (s g) = _
      rw [h, ha, hs]
  · rintro d' ⟨hd', _⟩
    apply Subtype.ext
    funext g
    have e' := hd' (s g)
    rw [hs] at e'
    exact e'

end Descent

section Permutation

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

private theorem orbitTransports (Γ X : Type*) [Group Γ] [MulAction Γ X] :
    ∃ l : X → Γ, ∀ g : Γ, ∀ i : X, (l (g • i))⁻¹ • (g • i) = (l i)⁻¹ • i := by
  let q := Quotient.mk (MulAction.orbitRel Γ X)
  have h (i : X) : ∃ g : Γ, g • (q i).out = i := by
    apply MulAction.mem_orbit_iff.mp
    apply MulAction.orbitRel_apply.mp
    exact Quotient.exact (Quotient.out_eq (q i)).symm
  choose l hl using h
  have e (i : X) : (l i)⁻¹ • i = (q i).out := inv_smul_eq_iff.mpr (hl i).symm
  refine ⟨l, fun g i => ?_⟩
  have he : q (g • i) = q i := Quotient.sound
    (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
  rw [e, e, he]

private theorem coboundaryOfFixed (Z : Γ → X → ℂˣ)
    (hZ : ∀ g h i, Z (g * h) i = Z g i * Z h (g⁻¹ • i))
    (R : Set Γ) (hR : ∀ g, ∃ h : Γ, h * g * h⁻¹ ∈ R)
    (hf : ∀ g ∈ R, ∀ i : X, g • i = i → Z g i = 1) :
    ∃ t : X → ℂˣ, ∀ g i, Z g i = (t i)⁻¹ * t (g⁻¹ • i) := by
  have hall (g : Γ) (i : X) (hi : g • i = i) : Z g i = 1 := by
    obtain ⟨h, hh⟩ := hR g
    have hfix : (h * g * h⁻¹) • (h • i) = h • i := by
      rw [mul_smul, inv_smul_smul, mul_smul, hi]
    have h : Z (h * g) (h • i) = Z h (h • i) := by
      calc
        _ = Z (h * g * h⁻¹ * h) (h • i) := by rw [inv_mul_cancel_right]
        _ = _ := by
          rw [hZ, hf _ hh _ hfix, one_mul, inv_smul_eq_iff.mpr hfix.symm]
    rw [hZ, inv_smul_smul] at h
    exact mul_left_cancel (h.trans (mul_one _).symm)
  have path (g h : Γ) (i : X) (hi : g⁻¹ • i = h⁻¹ • i) : Z g i = Z h i := by
    have hfix : (g * h⁻¹) • i = i := by rw [mul_smul, ← hi, smul_inv_smul]
    calc
      _ = Z (g * h⁻¹ * h) i := by rw [inv_mul_cancel_right]
      _ = _ := by rw [hZ, hall _ _ hfix, one_mul, inv_smul_eq_iff.mpr hfix.symm]
  obtain ⟨l, hl⟩ := orbitTransports Γ X
  refine ⟨fun i => (Z (l i) i)⁻¹, fun g i => ?_⟩
  have he : Z (g * l (g⁻¹ • i)) i = Z (l i) i := by
    apply path
    rw [mul_inv_rev, mul_smul, hl]
  rw [hZ] at he
  rw [inv_inv, ← he, mul_inv_cancel_right]

end Permutation

/-- Detect inflation on a dense generating set modulo commutators and
detect a coboundary on a permutation torus by its fixed coordinates. -/
theorem frobeniusDetection : FrobeniusDetectionStatement.{u,v,w} := by
  constructor
  · intro W _ _ _ Γ _ π hπ A _ _ _ _ _ ha S hd z hz
    constructor
    · intro hs
      exact descendCocycle π hπ ha z (trivialOnKernel π ha S hd z hz hs)
    · rintro ⟨d, ⟨h, _⟩, _⟩ g _
      have one : d.val 1 = 1 := by
        have eq := d.property 1 1
        rw [one_mul, one_smul] at eq
        exact mul_left_cancel (eq.symm.trans (mul_one _).symm)
      refine ⟨1, ?_⟩
      rw [← h, MonoidHom.mem_ker.mp g.property, one, smul_one, inv_one, one_mul]
  · intro Γ _ X _ A _ _ e he R hR z fixed
    let Z (g : Γ) (i : X) := e (z.val g) i
    have hZ (g h : Γ) (i : X) : Z (g * h) i = Z g i * Z h (g⁻¹ • i) := by
      unfold Z
      rw [z.property, map_mul, Pi.mul_apply, he]
    have global_of_fixed (hf : fixed) :
        Quotient.mk (cohomologySetoid Γ A) z = neutral Γ A := by
      obtain ⟨t, ht⟩ := coboundaryOfFixed Z hZ R hR hf
      apply (neutral_iff z).mpr
      refine ⟨e.symm t, fun g => e.injective ?_⟩
      funext i
      rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, he, e.apply_symm_apply]
      exact ht g i
    have local_of_global (h : Quotient.mk (cohomologySetoid Γ A) z = neutral Γ A) :
        ∀ g ∈ R, ∃ a : A, z.val g = a⁻¹ * (g • a) := by
      obtain ⟨a, ha⟩ := (neutral_iff z).mp h
      exact fun g _ => ⟨a, ha g⟩
    have fixed_of_local (h : ∀ g ∈ R, ∃ a : A, z.val g = a⁻¹ * (g • a)) : fixed := by
      intro g hg i hi
      obtain ⟨a, ha⟩ := h g hg
      rw [ha, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, he,
        inv_smul_eq_iff.mpr hi.symm, inv_mul_cancel]
    exact ⟨⟨fixed_of_local, local_of_global ∘ global_of_fixed⟩,
      ⟨global_of_fixed, fixed_of_local ∘ local_of_global⟩⟩

end Langlands.Stabilization.Ordinary.Local
