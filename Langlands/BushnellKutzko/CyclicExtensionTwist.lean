import Langlands.Representation.Induction.CarayolSupport
import Langlands.Representation.Twist.Definitions

/-!
# Representations of `J · w^ℤ` lying over an irreducible representation of `J`

Let `J ≤ H` be subgroups of a group `G` and `ρ` a finite-dimensional irreducible complex
representation of `J`. Suppose `w ∈ H` normalizes `J`, the conjugate `ρ^w` is equivalent to
`ρ`, and every element of `H` has the form `j * w ^ k` with `j ∈ J`.

* `exists_bijective_typeMap`: a finite-dimensional irreducible representation `Λ` of `H`
  containing `ρ` restricts to `J` as a representation equivalent to `ρ`.
* `exists_twist_equiv`: if `J` is normal in `H` and two representations `Λ`, `Λ'` of `H` have
  equivalent irreducible finite-dimensional restrictions to `J`, then `Λ'` is equivalent to
  the twist of `Λ` by a character of `H` that is trivial on `J`.
* `exists_monoidHom_comp_eq`: a homomorphism `ξ : H →* ℂˣ` that is trivial on the kernel of a
  homomorphism `N : H →* A` to a commutative group factors through `N`, because `ℂˣ` is
  divisible.
-/

noncomputable section

namespace Langlands.BushnellKutzko

open Langlands.Induction.Carayol

universe uG uW uV uV' uA

variable {G : Type uG} [Group G] {H J : Subgroup G} (hJH : J ≤ H)
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

section Eigen

variable {ρ : Representation ℂ J W} {Λ : Representation ℂ H V}
  (w : H) (hn : ∀ j ∈ J, (w : G) * j * (w : G)⁻¹ ∈ J) (T : W ≃ₗ[ℂ] W)
  (hT : ∀ (j : J) (x : W), T (ρ j x) = ρ ⟨(w : G) * j * (w : G)⁻¹, hn j j.2⟩ (T x))

include hT in
private theorem conj_isIntertwining (ψ : TypeMaps hJH ρ Λ) (j : J) (x : W) :
    Λ w⁻¹ (ψ (T (ρ j x))) = Λ (Subgroup.inclusion hJH j) (Λ w⁻¹ (ψ (T x))) := by
  have key : w⁻¹ * Subgroup.inclusion hJH ⟨(w : G) * j * (w : G)⁻¹, hn j j.2⟩ =
      Subgroup.inclusion hJH j * w⁻¹ :=
    Subtype.ext (by simp [mul_assoc])
  rw [hT, ψ.isIntertwining]
  change Λ w⁻¹ (Λ (Subgroup.inclusion hJH _) (ψ (T x))) = _
  rw [← Module.End.mul_apply, ← map_mul, key, map_mul, Module.End.mul_apply]

/-- The operator `ψ ↦ Λ(w⁻¹) ∘ ψ ∘ T` on the `J`-maps from `ρ` to the restriction of `Λ`. -/
def conjTypeMap : TypeMaps hJH ρ Λ →ₗ[ℂ] TypeMaps hJH ρ Λ where
  toFun ψ :=
    { toLinearMap := Λ w⁻¹ ∘ₗ ψ.toLinearMap ∘ₗ T.toLinearMap
      isIntertwining' := fun j => LinearMap.ext fun x =>
        conj_isIntertwining hJH w hn T hT ψ j x }
  map_add' ψ ψ' := by
    ext x
    simp
  map_smul' c ψ := by
    ext x
    simp

theorem conjTypeMap_apply (ψ : TypeMaps hJH ρ Λ) (x : W) :
    conjTypeMap hJH w hn T hT ψ x = Λ w⁻¹ (ψ (T x)) :=
  rfl

include hT in
/-- **The restriction to `J`.** If every element of `H` is `j * w ^ k` with `j ∈ J`, a
finite-dimensional irreducible representation of `H` containing the irreducible `ρ` restricts
to `J` as a representation equivalent to `ρ`: an eigenvector of `ψ ↦ Λ(w⁻¹) ∘ ψ ∘ T` is a
`J`-map whose image is `H`-stable. -/
theorem exists_bijective_typeMap [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (hρ : ρ.IsIrreducible) (hΛ : Λ.IsIrreducible)
    (hdec : ∀ h : H, ∃ j : J, ∃ k : ℤ, h = Subgroup.inclusion hJH j * w ^ k)
    (φ₀ : TypeMaps hJH ρ Λ) (hφ₀ : φ₀ ≠ 0) :
    ∃ ψ : TypeMaps hJH ρ Λ, Function.Bijective ψ := by
  have : Nontrivial (TypeMaps hJH ρ Λ) := ⟨⟨φ₀, 0, hφ₀⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (conjTypeMap (Λ := Λ) hJH w hn T hT)
  obtain ⟨ψ, hψ⟩ := hc.exists_hasEigenvector
  have hψ0 : ψ ≠ 0 := hψ.2
  have hpt (x : W) : Λ w⁻¹ (ψ (T x)) = c • ψ x := by
    rw [← conjTypeMap_apply hJH w hn T hT, hψ.apply_eq_smul]
    rfl
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hψ0
    ext x
    have h := hpt (T.symm x)
    rw [zero_smul, LinearEquiv.apply_symm_apply] at h
    have h' := congrArg (Λ w) h
    rwa [Representation.self_inv_apply, map_zero] at h'
  let R := LinearMap.range ψ.toLinearMap
  have hRJ (j : J) (v : V) (hv : v ∈ R) : Λ (Subgroup.inclusion hJH j) v ∈ R := by
    obtain ⟨x, rfl⟩ := hv
    exact ⟨ρ j x, LinearMap.congr_fun (ψ.isIntertwining' j) x⟩
  have hRw (v : V) (hv : v ∈ R) : Λ w v ∈ R := by
    obtain ⟨x, rfl⟩ := hv
    refine ⟨c⁻¹ • T x, ?_⟩
    change ψ (c⁻¹ • T x) = Λ w (ψ x)
    have h := congrArg (Λ w) (hpt x)
    rw [Representation.self_inv_apply, map_smul] at h
    rw [map_smul, h, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hRw' (v : V) (hv : v ∈ R) : Λ w⁻¹ v ∈ R := by
    obtain ⟨x, rfl⟩ := hv
    refine ⟨c • T.symm x, ?_⟩
    change ψ (c • T.symm x) = Λ w⁻¹ (ψ x)
    have h := hpt (T.symm x)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [map_smul, h]
  let K : Subgroup H :=
    { carrier := {g | ∀ v, Λ g v ∈ R ↔ v ∈ R}
      one_mem' := fun v => by simp
      mul_mem' := fun {a b} ha hb v => by
        rw [map_mul, Module.End.mul_apply, ha, hb]
      inv_mem' := fun {a} ha v => by
        rw [← ha (Λ a⁻¹ v), Representation.self_inv_apply] }
  have hKJ (j : J) : Subgroup.inclusion hJH j ∈ K := fun v => by
    refine ⟨fun hv => ?_, hRJ j v⟩
    have h := hRJ j⁻¹ _ hv
    rwa [map_inv, Representation.inv_self_apply] at h
  have hKw : w ∈ K := fun v => by
    refine ⟨fun hv => ?_, hRw v⟩
    have h := hRw' _ hv
    rwa [Representation.inv_self_apply] at h
  have hK (g : H) : g ∈ K := by
    obtain ⟨j, k, rfl⟩ := hdec g
    exact K.mul_mem (hKJ j) (K.zpow_mem hKw k)
  let S : Subrepresentation Λ :=
    { toSubmodule := R
      apply_mem_toSubmodule := fun g v hv => (hK g v).2 hv }
  have hS : S ≠ ⊥ := by
    intro hS
    apply hψ0
    ext x
    have hx : ψ x ∈ S.toSubmodule := ⟨x, rfl⟩
    rw [hS] at hx
    exact (Submodule.mem_bot ℂ).mp hx
  have hStop : S = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top S).resolve_left hS
  refine ⟨ψ, ?_, fun v => ?_⟩
  · have := hρ
    exact (Representation.IsIrreducible.injective_or_eq_zero ψ).resolve_right hψ0
  · have hv : v ∈ S.toSubmodule := by
      rw [hStop]
      exact Submodule.mem_top
    exact hv

end Eigen

section Twist

variable {V' : Type uV'} [AddCommGroup V'] [Module ℂ V']
  {Λ : Representation ℂ H V} {Λ' : Representation ℂ H V'}

/-- **Comparison by a character.** Let `J` be normal in `H`. If `Λ` and `Λ'` have equivalent
restrictions to `J`, and the restriction of `Λ` is irreducible and finite-dimensional, then `Λ'`
is equivalent to the twist of `Λ` by a character of `H` trivial on `J` (Schur's lemma applied
to `e⁻¹ Λ'(h) e Λ(h)⁻¹`). -/
theorem exists_twist_equiv [FiniteDimensional ℂ V]
    (hJn : ∀ h : H, ∀ j ∈ J, (h : G)⁻¹ * j * h ∈ J)
    (hirr : Representation.IsIrreducible (Λ.comp (Subgroup.inclusion hJH)))
    (e : Representation.Equiv (Λ.comp (Subgroup.inclusion hJH)) (Λ'.comp (Subgroup.inclusion hJH))) :
    ∃ ξ : H →* ℂˣ, (∀ j : J, ξ (Subgroup.inclusion hJH j) = 1) ∧
      Nonempty ((twist ξ Λ).Equiv Λ') := by
  let σ := Λ.comp (Subgroup.inclusion hJH)
  have := hirr
  have hntV : Nontrivial V := by
    have h := (Representation.irreducible_iff_isSimpleModule_asModule σ).mp hirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ J) (Representation.asModule σ)
  -- The `J`-endomorphism `e⁻¹ Λ'(h) e Λ(h)⁻¹` of `σ`.
  let D (h : H) : Representation.IntertwiningMap σ σ :=
    { toLinearMap := e.symm.toLinearMap ∘ₗ Λ' h ∘ₗ e.toLinearMap ∘ₗ Λ h⁻¹
      isIntertwining' := fun j => LinearMap.ext fun v => by
        let j' : J := ⟨(h : G)⁻¹ * j * h, hJn h j j.2⟩
        have hj' : Subgroup.inclusion hJH j' = h⁻¹ * Subgroup.inclusion hJH j * h :=
          Subtype.ext rfl
        have h1 : Λ h⁻¹ (Λ (Subgroup.inclusion hJH j) v) =
            Λ (Subgroup.inclusion hJH j') (Λ h⁻¹ v) := by
          rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, hj']
          group
        have h2 : Λ' h (Λ' (Subgroup.inclusion hJH j') (e (Λ h⁻¹ v))) =
            Λ' (Subgroup.inclusion hJH j) (Λ' h (e (Λ h⁻¹ v))) := by
          rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, hj']
          group
        change e.symm (Λ' h (e (Λ h⁻¹ (Λ (Subgroup.inclusion hJH j) v)))) =
          Λ (Subgroup.inclusion hJH j) (e.symm (Λ' h (e (Λ h⁻¹ v))))
        rw [h1]
        have h3 : e (σ j' (Λ h⁻¹ v)) = (Λ'.comp (Subgroup.inclusion hJH)) j' (e (Λ h⁻¹ v)) :=
          LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' j') _
        change e.symm (Λ' h (e (σ j' (Λ h⁻¹ v)))) = _
        rw [h3]
        change e.symm (Λ' h (Λ' (Subgroup.inclusion hJH j') (e (Λ h⁻¹ v)))) = _
        rw [h2]
        have h4 : e.symm ((Λ'.comp (Subgroup.inclusion hJH)) j (Λ' h (e (Λ h⁻¹ v)))) =
            σ j (e.symm (Λ' h (e (Λ h⁻¹ v)))) :=
          LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' j) _
        exact h4 }
  have hD (h : H) : ∃ c : ℂ, algebraMap ℂ (Representation.IntertwiningMap σ σ) c = D h :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed).2 (D h)
  choose c hc using hD
  -- The defining property: `Λ'(h) (e v) = c(h) • e (Λ(h) v)`.
  have hprop (h : H) (v : V) : Λ' h (e v) = c h • e (Λ h v) := by
    have h1 := LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap (hc h))
      (Λ h v)
    change c h • Λ h v = e.symm (Λ' h (e (Λ h⁻¹ (Λ h v)))) at h1
    rw [Representation.inv_self_apply] at h1
    have h2 := congrArg e h1
    rw [map_smul] at h2
    change c h • e (Λ h v) = e (e.symm (Λ' h (e v))) at h2
    rw [h2]
    exact (e.apply_symm_apply _).symm
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hcne (h : H) : c h ≠ 0 := by
    intro h0
    have h1 := hprop h v₀
    rw [h0, zero_smul] at h1
    have h2 := congrArg (Λ' h⁻¹) h1
    rw [Representation.inv_self_apply, map_zero] at h2
    exact hv₀ (e.injective (h2.trans (map_zero e).symm))
  -- A test vector `u h` with `e (Λ h (u h)) ≠ 0`.
  have hsep (h : H) (a b : ℂ) (hab : ∀ v, a • e (Λ h v) = b • e (Λ h v)) : a = b := by
    have h1 := hab (Λ h⁻¹ v₀)
    rw [Representation.self_inv_apply] at h1
    have hne : e v₀ ≠ 0 := fun h0 => hv₀ (e.injective (h0.trans (map_zero e).symm))
    exact smul_left_injective ℂ hne h1
  have hmul (a b : H) : c (a * b) = c a * c b := by
    apply hsep (a * b)
    intro v
    rw [← hprop, map_mul, Module.End.mul_apply, hprop, map_smul, hprop, smul_smul, mul_comm,
      ← Module.End.mul_apply, ← map_mul]
  have hone : c 1 = 1 := by
    have h1 := hmul 1 1
    rw [mul_one] at h1
    exact (mul_eq_left₀ (hcne 1)).mp h1.symm
  let ξ₀ : H →* ℂ :=
    { toFun := c
      map_one' := hone
      map_mul' := hmul }
  let ξ : H →* ℂˣ := ξ₀.toHomUnits
  have hξ (h : H) : (ξ h : ℂ) = c h := rfl
  refine ⟨ξ, fun j => ?_, ⟨Representation.Equiv.mk e.toLinearEquiv fun h => ?_⟩⟩
  · apply Units.ext
    rw [hξ, Units.val_one]
    apply hsep (Subgroup.inclusion hJH j)
    intro v
    rw [← hprop, one_smul]
    exact (LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' j) v).symm
  · apply LinearMap.ext
    intro v
    change e ((ξ h : ℂ) • Λ h v) = Λ' h (e v)
    rw [map_smul, hξ, hprop]

end Twist

section Extension

variable {K : Type uG} [Group K] {A : Type uA} [CommGroup A]

/-- `ℂˣ` is a divisible group. -/
private theorem pow_surjective_units (k : ℤ) (hk : k ≠ 0) :
    Function.Surjective (fun z : ℂˣ => z ^ k) := by
  intro z
  have key (m : ℕ) (hm : m ≠ 0) (y : ℂˣ) : ∃ x : ℂˣ, x ^ m = y := by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ) (Nat.pos_of_ne_zero hm)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hm] at hx
      exact y.ne_zero hx.symm
    exact ⟨Units.mk0 x hx0, Units.ext (by simpa using hx)⟩
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · have hm : m ≠ 0 := by exact_mod_cast hk
    obtain ⟨x, hx⟩ := key m hm z
    exact ⟨x, by simpa using hx⟩
  · have hm : m ≠ 0 := by
      intro h
      exact hk (by simp [h])
    obtain ⟨x, hx⟩ := key m hm z⁻¹
    exact ⟨x, by simp [zpow_neg, hx]⟩

/-- **Extension of characters.** If `ξ : K →* ℂˣ` is trivial on the kernel of `N : K →* A`
with `A` commutative, then `ξ = ψ ∘ N` for some `ψ : A →* ℂˣ`: `ξ` factors through the image
of `N`, and homomorphisms from a subgroup extend because `ℂˣ` is divisible. -/
theorem exists_monoidHom_comp_eq (N : K →* A) (ξ : K →* ℂˣ)
    (hξ : ∀ k, N k = 1 → ξ k = 1) : ∃ ψ : A →* ℂˣ, ∀ k, ψ (N k) = ξ k := by
  have hker : N.ker ≤ ξ.ker := fun k hk => hξ k hk
  let ξbar : N.range →* ℂˣ :=
    (QuotientGroup.lift N.ker ξ hker).comp (QuotientGroup.quotientKerEquivRange N).symm.toMonoidHom
  have hξbar (k : K) : ξbar (N.rangeRestrict k) = ξ k := by
    change QuotientGroup.lift N.ker ξ hker ((QuotientGroup.quotientKerEquivRange N).symm
      (N.rangeRestrict k)) = ξ k
    have : (QuotientGroup.quotientKerEquivRange N).symm (N.rangeRestrict k) =
        (k : K ⧸ N.ker) := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    rw [this, QuotientGroup.lift_mk]
  let _ : DivisibleBy (Additive ℂˣ) ℤ :=
    divisibleByOfSMulRightSurj _ _ fun {k} hk => pow_surjective_units k hk
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive N.range.subtype) Subtype.val_injective (MonoidHom.toAdditive ξbar)
  refine ⟨MonoidHom.toAdditive.symm g, fun k => ?_⟩
  have h := DFunLike.congr_fun hg (Additive.ofMul (N.rangeRestrict k))
  rw [← hξbar]
  exact h

end Extension

end Langlands.BushnellKutzko
