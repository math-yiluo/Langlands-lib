import Langlands.Representation.Twist.AlgebraProof
import Langlands.Representation.Clifford.Twist

/-! # Extensions of a representation of a normal subgroup differ by characters -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Representation

universe uG uV

variable {H : Type uG} [Group H] (N : Subgroup H)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Every intertwining map from the restriction of `π` to `N` to itself is a scalar. -/
def HasScalarRestrictionEndomorphisms (π : Representation ℂ H V) : Prop :=
  ∀ f : IntertwiningMap (π.comp N.subtype : Representation ℂ N V)
      (π.comp N.subtype : Representation ℂ N V),
    ∃ c : ℂ, f = c • IntertwiningMap.id (π.comp N.subtype : Representation ℂ N V)

omit [Group H] in
private theorem eq_of_smul_eq_smul [Nontrivial V] {L : V →ₗ[ℂ] V} (hL : Function.Injective L)
    {a b : ℂ} (h : a • L = b • L) : a = b := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hLv : L v ≠ 0 := fun h0 => hv (hL (h0.trans (map_zero L).symm))
  exact smul_left_injective ℂ hLv (LinearMap.congr_fun h v)

private theorem injective_of_rep (π : Representation ℂ H V) (h : H) :
    Function.Injective (π h) := by
  intro v w hvw
  have := congrArg (π h⁻¹) hvw
  rwa [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this

variable {N}

private theorem comm_of_comp_subtype_eq [N.Normal] (π π' : Representation ℂ H V)
    (hres : π'.comp N.subtype = π.comp N.subtype) (h : H) (x : N) :
    (π' h * π h⁻¹) * π x = π x * (π' h * π h⁻¹) := by
  have hy : h⁻¹ * (x : H) * h ∈ N := by
    have := Subgroup.Normal.conj_mem ‹N.Normal› (x : H) x.property h⁻¹
    rwa [inv_inv] at this
  have hπ' : ∀ y : N, π' y = π y := fun y => DFunLike.congr_fun hres y
  have e := hπ' ⟨_, hy⟩
  dsimp only at e
  calc (π' h * π h⁻¹) * π x = π' h * π (h⁻¹ * x * h) * π h⁻¹ := by
        rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul,
          show h⁻¹ * (x : H) * h * h⁻¹ = h⁻¹ * x by group]
    _ = π' h * π' (h⁻¹ * x * h) * π h⁻¹ := by rw [e]
    _ = π x * (π' h * π h⁻¹) := by
        rw [← map_mul π', show h * (h⁻¹ * (x : H) * h) = x * h by group, map_mul, hπ' x,
          mul_assoc]

/-- Two representations of `H` on the same nonzero space with the same restriction to a normal
subgroup `N`, such that every self-intertwiner of that restriction is scalar, differ by a
character of `H` trivial on `N`. -/
theorem exists_twist_eq_of_comp_subtype_eq [N.Normal] [Nontrivial V] (π π' : Representation ℂ H V)
    (hres : π'.comp N.subtype = π.comp N.subtype) (hS : HasScalarRestrictionEndomorphisms N π) :
    ∃ χ : H →* ℂˣ, N ≤ χ.ker ∧ π' = Langlands.twist χ π := by
  have hscalar : ∀ h : H, ∃ c : ℂ, π' h * π h⁻¹ = c • (1 : V →ₗ[ℂ] V) := by
    intro h
    obtain ⟨c, hc⟩ := hS ((π' h * π h⁻¹).intertwiningMap_of_isIntertwiningMap _ _
      (fun x v => LinearMap.congr_fun (comm_of_comp_subtype_eq π π' hres h x) v))
    exact ⟨c, LinearMap.ext fun v => congrArg (fun g => g v) hc⟩
  choose c hc using hscalar
  have hval : ∀ h : H, π' h = c h • π h := by
    intro h
    have := congrArg (· * π h) (hc h)
    rwa [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, smul_mul_assoc, one_mul] at this
  have hc0 : ∀ h : H, c h ≠ 0 := by
    intro h h0
    have hinj := injective_of_rep π' h
    rw [hval h, h0, zero_smul] at hinj
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (hinj (show (0 : V →ₗ[ℂ] V) v = (0 : V →ₗ[ℂ] V) 0 by simp))
  have hmul : ∀ g h : H, c (g * h) = c g * c h := by
    intro g h
    apply eq_of_smul_eq_smul (injective_of_rep π (g * h))
    rw [← hval, map_mul, map_mul, hval, hval, smul_mul_smul_comm]
  let χ : H →* ℂˣ :=
    { toFun := fun h => Units.mk0 (c h) (hc0 h)
      map_one' := by
        apply Units.ext
        apply eq_of_smul_eq_smul (injective_of_rep π 1)
        rw [Units.val_mk0, ← hval, map_one, map_one, Units.val_one, one_smul]
      map_mul' := fun g h => Units.ext (hmul g h) }
  refine ⟨χ, fun x hx => ?_, ?_⟩
  · rw [MonoidHom.mem_ker]
    apply Units.ext
    apply eq_of_smul_eq_smul (injective_of_rep π x)
    have hx' : π' x = π x := DFunLike.congr_fun hres ⟨x, hx⟩
    rw [Units.val_one, one_smul]
    change c x • π x = π x
    rw [← hval, hx']
  · ext h v
    change π' h v = (c h) • π h v
    rw [hval h]
    rfl

/-- If every self-intertwiner of the restriction of `π` to `N` is scalar, a nonzero linear map
that commutes with `N` and satisfies `f (a h • π h v) = b h • π h (f v)` forces `a = b`. -/
private theorem scalar_eq_of_intertwining (π : Representation ℂ H V)
    (hS : HasScalarRestrictionEndomorphisms N π) (f : V →ₗ[ℂ] V) (hf : f ≠ 0)
    (hN : ∀ (x : N) (v : V), f (π x v) = π x (f v)) (a b : H → ℂ)
    (hH : ∀ h v, f (a h • π h v) = b h • π h (f v)) (h : H) : a h = b h := by
  obtain ⟨c, hc⟩ := hS (f.intertwiningMap_of_isIntertwiningMap _ _ hN)
  have hfv : ∀ v, f v = c • v := fun v => congrArg (fun g => g v) hc
  obtain ⟨v, hv⟩ : ∃ v : V, f v ≠ 0 := by
    by_contra hcon
    exact hf (LinearMap.ext fun w => not_not.mp fun hw => hcon ⟨w, hw⟩)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hv (by rw [hfv, zero_smul])
  have hv0 : v ≠ 0 := fun h0 => hv (by rw [h0, map_zero])
  have h1 := hH h v
  rw [map_smul, hfv, hfv, map_smul, smul_comm (a h) c, smul_comm (b h) c] at h1
  have hw : π h v ≠ 0 := fun h0 => hv0 (injective_of_rep π h (h0.trans (map_zero _).symm))
  exact smul_left_injective ℂ hw (smul_right_injective V hc0 h1)

/-- For characters trivial on `N`, a nonzero intertwining map between the twists of `π` by the
two characters forces them to agree, when every self-intertwiner of the restriction of `π` to `N`
is scalar. -/
theorem eq_of_twist_intertwiningMap (π : Representation ℂ H V)
    (hS : HasScalarRestrictionEndomorphisms N π) {χ χ' : H →* ℂˣ} (hχ : N ≤ χ.ker)
    (hχ' : N ≤ χ'.ker) (f : (Langlands.twist χ π).IntertwiningMap (Langlands.twist χ' π))
    (hf : f ≠ 0) : χ = χ' := by
  have hf' : f.toLinearMap ≠ 0 := fun h0 => hf (IntertwiningMap.ext h0)
  have hN : ∀ (x : N) (v : V), f.toLinearMap (π x v) = π x (f.toLinearMap v) := by
    intro x v
    have h := f.isIntertwining _ _ (x : H) v
    change f ((χ x : ℂ) • π x v) = (χ' x : ℂ) • π x (f v) at h
    rwa [MonoidHom.mem_ker.mp (hχ x.property), MonoidHom.mem_ker.mp (hχ' x.property),
      Units.val_one, one_smul, one_smul] at h
  refine MonoidHom.ext fun h => Units.ext ?_
  exact scalar_eq_of_intertwining π hS f.toLinearMap hf' hN (fun h => (χ h : ℂ))
    (fun h => (χ' h : ℂ)) (fun h v => f.isIntertwining _ _ h v) h

/-- A twist of `π` by a nontrivial character trivial on `N` admits no nonzero intertwining map to
`π`, when every self-intertwiner of the restriction of `π` to `N` is scalar. -/
theorem twist_intertwiningMap_eq_zero (π : Representation ℂ H V)
    (hS : HasScalarRestrictionEndomorphisms N π) {χ : H →* ℂˣ} (hχ : N ≤ χ.ker) (hχ1 : χ ≠ 1)
    (f : (Langlands.twist χ π).IntertwiningMap π) : f = 0 := by
  by_contra hf
  apply hχ1
  have hf' : f.toLinearMap ≠ 0 := fun h0 => hf (IntertwiningMap.ext h0)
  have hN : ∀ (x : N) (v : V), f.toLinearMap (π x v) = π x (f.toLinearMap v) := by
    intro x v
    have h := f.isIntertwining _ _ (x : H) v
    change f ((χ x : ℂ) • π x v) = π x (f v) at h
    rwa [MonoidHom.mem_ker.mp (hχ x.property), Units.val_one, one_smul] at h
  refine MonoidHom.ext fun h => Units.ext ?_
  exact scalar_eq_of_intertwining π hS f.toLinearMap hf' hN (fun h => (χ h : ℂ)) (fun _ => 1)
    (fun h v => by
      show f.toLinearMap ((χ h : ℂ) • π h v) = (1 : ℂ) • π h (f.toLinearMap v)
      rw [one_smul]
      exact f.isIntertwining _ _ h v) h

end Langlands.KazhdanPatterson
