import Langlands.Representation.Clifford.TwistSeparation

/-!
# Lifting restricted intertwiners through a separating family of self-twists

Let `N` be a normal subgroup of finite index of `G` containing every commutator, and `Z` a
subgroup. A nonzero intertwiner between the restrictions to `N` of two representations with the
same scalar action on `Z` gives a nonzero intertwiner of representations of `G`, when one of the
two representations is isomorphic to its twists by a family of characters whose common kernel is
`Z ⊔ N`. Neither representation needs to be irreducible.
-/

noncomputable section

namespace Langlands.Clifford

open Representation

universe uG uY uV uW

variable {G : Type uG} [Group G]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- A nonzero intertwiner into a twist forces the twisting character to be trivial on a subgroup
that acts by the same scalars on both sides. -/
theorem twist_eq_one_of_intertwining (Z : Subgroup G) (ρ : Representation ℂ G V)
    (σ : Representation ℂ G W) (ω : Z →* ℂˣ)
    (hω : ∀ (z : Z) (v : V), ρ z v = (ω z : ℂ) • v)
    (hω' : ∀ (z : Z) (w : W), σ z w = (ω z : ℂ) • w)
    (χ : G →* ℂˣ) (t : ρ.IntertwiningMap (Langlands.twist χ σ)) (ht : t ≠ 0) (z : Z) :
    χ z = 1 := by
  obtain ⟨v, hv⟩ : ∃ v, t v ≠ 0 := by
    by_contra h
    exact ht (IntertwiningMap.ext (LinearMap.ext fun v => not_not.mp fun hv => h ⟨v, hv⟩))
  have h1 := IntertwiningMap.isIntertwining ρ (Langlands.twist χ σ) t (z : G) v
  change t (ρ z v) = (χ z : ℂ) • σ z (t v) at h1
  rw [hω, map_smul, hω'] at h1
  have hw : (ω z : ℂ) • t v ≠ 0 := smul_ne_zero (ω z).ne_zero hv
  have h2 : (1 : ℂ) • ((ω z : ℂ) • t v) = (χ z : ℂ) • ((ω z : ℂ) • t v) := by
    rw [one_smul]
    exact h1
  exact Units.ext (smul_left_injective ℂ hw h2).symm

section Lifting

variable (N Z : Subgroup G) [N.Normal] [N.FiniteIndex] [(Z ⊔ N).Normal] [(Z ⊔ N).FiniteIndex]
  (hcomm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N)
  {Y : Type uY} [Group Y] (ψ : Y →* G →* ℂˣ) (hψK : ∀ y, Z ⊔ N ≤ (ψ y).ker)
  (hsep : ∀ x : G, (∀ y, ψ y x = 1) → x ∈ Z ⊔ N)
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
  (ω : Z →* ℂˣ) (hω : ∀ (z : Z) (v : V), ρ z v = (ω z : ℂ) • v)
  (hω' : ∀ (z : Z) (w : W), σ z w = (ω z : ℂ) • w)

omit [N.Normal] [N.FiniteIndex] in
include hcomm hψK hsep in
/-- A character trivial on `N` that admits a nonzero intertwiner into a twist, between two
representations with the same scalars on `Z`, belongs to the separating family. -/
theorem exists_eq_of_twist_intertwining {V' : Type uV} {W' : Type uW} [AddCommGroup V']
    [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] (ρ' : Representation ℂ G V')
    (σ' : Representation ℂ G W') (hρ' : ∀ (z : Z) (v : V'), ρ' z v = (ω z : ℂ) • v)
    (hσ' : ∀ (z : Z) (w : W'), σ' z w = (ω z : ℂ) • w)
    (χ : G →* ℂˣ) (hχN : N ≤ χ.ker) (t : ρ'.IntertwiningMap (Langlands.twist χ σ'))
    (ht : t ≠ 0) : ∃ y, ψ y = χ := by
  have hχZ := twist_eq_one_of_intertwining Z ρ' σ' ω hρ' hσ' χ t ht
  have hK : Z ⊔ N ≤ χ.ker := sup_le (fun z hz => hχZ ⟨z, hz⟩) hχN
  have hcommK : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ Z ⊔ N :=
    fun x y => (le_sup_right : N ≤ Z ⊔ N) (hcomm x y)
  exact CharacterSeparation.exists_eq_of_separating (Z ⊔ N) hcommK ψ hψK hsep χ hK

include hcomm hψK hsep hω hω' in
/-- If the first representation is isomorphic to all its twists in the separating family, a
nonzero intertwiner between the restrictions to `N` gives a nonzero intertwiner of
representations of `G`. -/
theorem exists_intertwining_of_restriction
    (htwist : ∀ y, Nonempty (ρ.Equiv (Langlands.twist (ψ y) ρ)))
    (P : IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype)) (hP : P ≠ 0) :
    ∃ T : ρ.IntertwiningMap σ, T ≠ 0 := by
  obtain ⟨χ, hχN, t, ht⟩ := exists_twist_intertwining_of_finiteIndex N ρ σ hcomm P hP
  obtain ⟨y, hy⟩ := exists_eq_of_twist_intertwining N Z hcomm ψ hψK hsep ω ρ σ hω hω' χ hχN t ht
  obtain ⟨E⟩ := htwist y⁻¹
  have hinv (g : G) : (ψ y⁻¹ g : ℂ) * (χ g : ℂ) = 1 := by
    rw [map_inv, ← hy, MonoidHom.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  let u : (Langlands.twist (ψ y⁻¹) ρ).IntertwiningMap σ :=
    { toLinearMap := t.toLinearMap
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro v
        change t ((ψ y⁻¹ g : ℂ) • ρ g v) = σ g (t v)
        rw [map_smul, IntertwiningMap.isIntertwining ρ (Langlands.twist χ σ) t g v]
        change (ψ y⁻¹ g : ℂ) • ((χ g : ℂ) • σ g (t v)) = σ g (t v)
        rw [smul_smul, hinv, one_smul] }
  refine ⟨u.comp E.toIntertwiningMap, fun h0 => ht ?_⟩
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have h := congrArg (fun T : ρ.IntertwiningMap σ => T (E.symm v)) h0
  change t (E (E.symm v)) = 0 at h
  rw [Representation.Equiv.apply_symm_apply] at h
  exact h

include hcomm hψK hsep hω hω' in
/-- If the first representation is isomorphic to all its twists in the separating family, a
nonzero intertwiner from the restriction of the second representation to `N` to that of the
first gives a nonzero intertwiner of representations of `G`. -/
theorem exists_intertwining_of_restriction_symm
    (htwist : ∀ y, Nonempty (ρ.Equiv (Langlands.twist (ψ y) ρ)))
    (P : IntertwiningMap (σ.comp N.subtype) (ρ.comp N.subtype)) (hP : P ≠ 0) :
    ∃ T : σ.IntertwiningMap ρ, T ≠ 0 := by
  obtain ⟨χ, hχN, t, ht⟩ := exists_twist_intertwining_of_finiteIndex N σ ρ hcomm P hP
  obtain ⟨y, rfl⟩ := exists_eq_of_twist_intertwining N Z hcomm ψ hψK hsep ω σ ρ hω' hω χ hχN t ht
  obtain ⟨E⟩ := htwist y
  refine ⟨E.symm.toIntertwiningMap.comp t, fun h0 => ht ?_⟩
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro w
  have h := congrArg (fun T : σ.IntertwiningMap ρ => E (T w)) h0
  change E (E.symm (t w)) = E 0 at h
  rw [Representation.Equiv.apply_symm_apply, map_zero] at h
  exact h

end Lifting

end Langlands.Clifford
