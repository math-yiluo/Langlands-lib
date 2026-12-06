import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Group

/-! # Fixed two-factor decompositions under a finite group with divisible overlap -/

namespace Langlands.GroupTheory

variable {Γ G : Type*} [Group Γ] [Fintype Γ] [Group G]

/-- Let a finite group `Γ` act on a group `G` by automorphisms, and let `U`, `V` be `Γ`-stable
subgroups whose intersection is commutative, uniquely divisible by `|Γ|` and torsion-free for
`|Γ|`. If `u * v` is fixed by `Γ` with `u ∈ U` and `v ∈ V`, then `u * v = u₀ * v₀` with
`u₀ ∈ U` and `v₀ ∈ V` both fixed by `Γ`. -/
theorem exists_fixed_factors_of_divisible (act : Γ → MulAut G)
    (hact : ∀ σ τ x, act (σ * τ) x = act σ (act τ x))
    (U V : Subgroup G) (hU : ∀ σ, ∀ u ∈ U, act σ u ∈ U) (hV : ∀ σ, ∀ v ∈ V, act σ v ∈ V)
    (hcomm : ∀ a ∈ U ⊓ V, ∀ b ∈ U ⊓ V, a * b = b * a)
    (hdiv : ∀ m ∈ U ⊓ V, ∃ m' ∈ U ⊓ V, m' ^ Fintype.card Γ = m)
    (htors : ∀ m ∈ U ⊓ V, m ^ Fintype.card Γ = 1 → m = 1)
    {u v : G} (hu : u ∈ U) (hv : v ∈ V) (hfix : ∀ σ, act σ (u * v) = u * v) :
    ∃ u₀ ∈ U, ∃ v₀ ∈ V, u₀ * v₀ = u * v ∧ (∀ σ, act σ u₀ = u₀) ∧ ∀ σ, act σ v₀ = v₀ := by
  classical
  let c : Γ → G := fun σ => u⁻¹ * act σ u
  have hu' (σ : Γ) : act σ u = u * c σ := by simp only [c, mul_inv_cancel_left]
  have hv' (σ : Γ) : act σ v = (c σ)⁻¹ * v := by
    have h := hfix σ
    rw [map_mul, hu', mul_assoc, mul_right_inj] at h
    exact eq_inv_mul_iff_mul_eq.mpr h
  have hcM (σ : Γ) : c σ ∈ U ⊓ V := by
    refine Subgroup.mem_inf.mpr ⟨U.mul_mem (U.inv_mem hu) (hU σ u hu), ?_⟩
    have h : c σ = v * (act σ v)⁻¹ := by rw [hv']; group
    rw [h]
    exact V.mul_mem hv (V.inv_mem (hV σ v hv))
  have hcocycle (σ τ : Γ) : c (σ * τ) = c σ * act σ (c τ) := by
    simp only [c, hact, map_mul, map_inv]
    group
  let M := U ⊓ V
  let _ : CommGroup M :=
    { (inferInstance : Group M) with mul_comm := fun a b => Subtype.ext (hcomm a a.2 b b.2) }
  let actM (σ : Γ) : M →* M :=
    { toFun := fun m => ⟨act σ m, Subgroup.mem_inf.mpr
        ⟨hU σ m (Subgroup.mem_inf.mp m.2).1, hV σ m (Subgroup.mem_inf.mp m.2).2⟩⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp }
  have actM_coe (σ : Γ) (m : M) : ((actM σ m : M) : G) = act σ m := rfl
  let cM : Γ → M := fun σ => ⟨c σ, hcM σ⟩
  have hcocycleM (σ τ : Γ) : actM σ (cM τ) = (cM σ)⁻¹ * cM (σ * τ) := by
    ext
    simp only [actM_coe, Subgroup.coe_mul, Subgroup.coe_inv, cM, hcocycle]
    group
  let P : M := ∏ τ, cM τ
  have hP (σ : Γ) : actM σ P = (cM σ)⁻¹ ^ Fintype.card Γ * P := by
    simp only [P, map_prod, hcocycleM, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
    congr 1
    exact Fintype.prod_equiv (Equiv.mulLeft σ) _ _ (fun τ => rfl)
  obtain ⟨m', hm'M, hm'⟩ := hdiv P P.2
  let mM : M := ⟨m', hm'M⟩
  have hmM : mM ^ Fintype.card Γ = P := Subtype.ext (by simp [mM, hm'])
  have hkeyM (σ : Γ) : cM σ * actM σ mM = mM := by
    have h1 : (cM σ * actM σ mM * mM⁻¹) ^ Fintype.card Γ = 1 := by
      rw [mul_pow, mul_pow, ← map_pow (actM σ), hmM, hP, inv_pow, inv_pow, hmM]
      group
    have h2 := htors _ (cM σ * actM σ mM * mM⁻¹).2 (by
      have h := congrArg Subtype.val h1
      simpa using h)
    have h3 : cM σ * actM σ mM * mM⁻¹ = 1 := Subtype.ext (by simpa using h2)
    exact mul_inv_eq_one.mp h3
  have hkey (σ : Γ) : c σ * act σ m' = m' := congrArg Subtype.val (hkeyM σ)
  refine ⟨u * m', U.mul_mem hu (Subgroup.mem_inf.mp hm'M).1, m'⁻¹ * v,
    V.mul_mem (V.inv_mem (Subgroup.mem_inf.mp hm'M).2) hv, by group, fun σ => ?_, fun σ => ?_⟩
  · rw [map_mul, hu', mul_assoc, hkey]
  · have h : (act σ m')⁻¹ * (c σ)⁻¹ = m'⁻¹ := by rw [← mul_inv_rev, hkey]
    rw [map_mul, map_inv, hv', ← mul_assoc, h]

end Langlands.GroupTheory
