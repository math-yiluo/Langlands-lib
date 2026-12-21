import Langlands.Endoscopy.StableOrbit
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Int.GCD

/-! # Descent of conjugacy from coprime transporter orbits -/

noncomputable section
namespace Langlands.Endoscopy.StableOrbit
open MulAction

variable {Γ G X : Type*} [Group Γ] [Group G] [MulAction Γ X] [MulAction G X]
  [MulDistribMulAction Γ G] [SMulDistribClass Γ G X] {x : fixedPoints Γ X}
  (g h : Transporter G x)

private theorem exists_norm (hc : ∀ a b : isotropy G x, a * b = b * a)
    (u : G) (hu : u • (h.val • x.val) = g.val • x.val) [Finite (orbit Γ u)] :
    ∃ a : isotropy G x, ∀ σ : Γ, σ • a =
      ((transporterCocycle G x g).val σ)⁻¹ ^ Nat.card (orbit Γ u) *
        ((transporterCocycle G x h).val σ) ^ Nat.card (orbit Γ u) * a := by
  let : CommGroup (isotropy G x) := { (inferInstance : Group (isotropy G x)) with mul_comm := hc }
  let := Fintype.ofFinite (orbit Γ u)
  have hem (v : orbit Γ u) : v.val • (h.val • x.val) = g.val • x.val := by
    obtain ⟨v, σ, rfl⟩ := v
    have H := congrArg (fun z : X => σ • z) hu
    change σ • (u • (h.val • x.val)) = σ • (g.val • x.val) at H
    rw [smul_distrib_smul, h.property σ, g.property σ] at H
    exact H
  let t (v : orbit Γ u) : isotropy G x := ⟨g.val⁻¹ * v.val * h.val, by
    change (g.val⁻¹ * v.val * h.val) • x.val = x.val
    rw [mul_smul, mul_smul, hem, inv_smul_smul]⟩
  refine ⟨∏ v, t v, fun σ => ?_⟩
  let b := ((transporterCocycle G x g).val σ)⁻¹
  let c := (transporterCocycle G x h).val σ
  have key (v : orbit Γ u) : σ • t v = b * c * t (σ • v) := by
    rw [mul_right_comm]
    apply Subtype.ext
    change σ • (g.val⁻¹ * v.val * h.val) = (g.val⁻¹ * σ • g.val)⁻¹ *
      (g.val⁻¹ * (σ • v.val) * h.val) * (h.val⁻¹ * σ • h.val)
    rw [smul_mul', smul_mul', smul_inv']
    group
  rw [Finset.smul_prod']
  simp_rw [key]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_pow,
    Nat.card_eq_fintype_card]
  exact congrArg (_ * ·) (Equiv.prod_comp (MulAction.toPerm σ) t)

private theorem bezout {A : Type*} [CommGroup A] [MulDistribMulAction Γ A]
    {m n : ℕ} (hmn : m.Coprime n) (b c : Γ → A)
    (ha : ∃ a : A, ∀ σ : Γ, σ • a = (b σ)⁻¹ ^ m * (c σ) ^ m * a)
    (hd : ∃ d : A, ∀ σ : Γ, σ • d = (b σ)⁻¹ ^ n * (c σ) ^ n * d) :
    ∃ z : A, ∀ σ : Γ, σ • z = (b σ)⁻¹ * c σ * z := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨d, hd⟩ := hd
  refine ⟨a ^ (m.gcdA n) * d ^ (m.gcdB n), fun σ => ?_⟩
  have he : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hmn.gcd_eq_one, Nat.cast_one]
  rw [smul_mul', smul_zpow', smul_zpow', ha, hd, ← mul_pow, ← mul_pow, mul_zpow, mul_zpow,
    mul_mul_mul_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
    ← zpow_add, he, zpow_one]

/-- Two finite coprime orbits in the transporter imply rational conjugacy if
the stabilizer is commutative. -/
theorem rationalClass_eq_of_coprime (hc : ∀ a b : isotropy G x, a * b = b * a)
    (u v : G) (hu : u • (h.val • x.val) = g.val • x.val)
    (hv : v • (h.val • x.val) = g.val • x.val) [Finite (orbit Γ u)] [Finite (orbit Γ v)]
    (hmn : (Nat.card (orbit Γ u)).Coprime (Nat.card (orbit Γ v))) :
    rationalClass G x g = rationalClass G x h := by
  let : CommGroup (isotropy G x) := { (inferInstance : Group (isotropy G x)) with mul_comm := hc }
  obtain ⟨z, hz⟩ := bezout hmn (transporterCocycle G x g).val (transporterCocycle G x h).val
    (exists_norm g h hc u hu) (exists_norm g h hc v hv)
  unfold rationalClass
  apply Quotient.sound
  refine ⟨⟨g.val * z.val * h.val⁻¹, ?_⟩, ?_⟩
  · intro σ
    have he := congrArg Subtype.val (hz σ)
    change σ • z.val = (g.val⁻¹ * σ • g.val)⁻¹ * (h.val⁻¹ * σ • h.val) * z.val at he
    have comm := congrArg Subtype.val (hc ((transporterCocycle G x h).val σ) z)
    change (h.val⁻¹ * σ • h.val) * z.val = z.val * (h.val⁻¹ * σ • h.val) at comm
    change σ • (g.val * z.val * h.val⁻¹) = _
    rw [smul_mul', smul_mul', smul_inv', he, mul_assoc (g.val⁻¹ * σ • g.val)⁻¹, comm]
    group
  · change (g.val * z.val * h.val⁻¹) • (h.val • x.val) = g.val • x.val
    rw [mul_smul, inv_smul_smul, mul_smul, show z.val • x.val = x.val from z.property]

variable {C : Type*} [Finite C] (r : C → Transporter G x)

/-- A single modulus controlling rational conjugacy of the chosen representatives. -/
def transporterModulus : ℕ :=
  letI := Fintype.ofFinite C
  ∏ i : C × C, Nat.card (orbit Γ ((r i.1).val * (r i.2).val⁻¹))

omit [SMulDistribClass Γ G X] in
theorem transporterModulus_pos (hf : ∀ a : G, (orbit Γ a).Finite) :
    0 < transporterModulus r := by
  let := Fintype.ofFinite C
  apply Finset.prod_pos
  intro i _
  let a := (r i.1).val * (r i.2).val⁻¹
  have := (hf a).to_subtype
  have : Nonempty (orbit Γ a) := ⟨⟨a, mem_orbit_self a⟩⟩
  exact Nat.card_pos

set_option maxHeartbeats 750000 in
/-- If two endpoints become conjugate by an element fixed by a subgroup of
index prime to the modulus, their original rational classes coincide. -/
theorem rationalClass_eq_of_index (hc : ∀ a b : isotropy G x, a * b = b * a)
    (hf : ∀ a : G, (orbit Γ a).Finite) (H : Subgroup Γ)
    (hH : (transporterModulus r).Coprime H.index)
    (i j : C) (u : G) (hu : u • ((r j).val • x.val) = (r i).val • x.val)
    (hfix : ∀ σ ∈ H, σ • u = u) : rationalClass G x (r i) = rationalClass G x (r j) := by
  let := Fintype.ofFinite C
  let a := (r i).val * (r j).val⁻¹
  have := (hf a).to_subtype
  have := (hf u).to_subtype
  refine rationalClass_eq_of_coprime _ _ hc a u (by unfold a; rw [mul_smul, inv_smul_smul]) hu ?_
  refine Nat.Coprime.of_dvd ?_ ?_ hH
  · unfold transporterModulus
    exact Finset.dvd_prod_of_mem (fun k : C × C =>
      Nat.card (orbit Γ ((r k.1).val * (r k.2).val⁻¹))) (Finset.mem_univ (i,j))
  · rw [Nat.card_congr (orbitEquivQuotientStabilizer Γ u)]
    exact Subgroup.index_dvd_of_le (show H ≤ stabilizer Γ u from fun σ hσ => hfix σ hσ)

end Langlands.Endoscopy.StableOrbit
