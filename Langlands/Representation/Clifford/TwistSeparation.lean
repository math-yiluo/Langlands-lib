import Langlands.Representation.Clifford.FiniteIndexTwist
import Langlands.GroupTheory.FiniteCharacterSeparation

/-!
# Uniqueness from a separating family of self-twists

Let `N` be a finite-index normal subgroup of `G` containing every commutator of `G`, and let `Z`
be a subgroup. Two irreducible complex representations of `G` with the same scalar action on
`Z`, whose restrictions to `N` admit a nonzero intertwiner, differ by a character of `G`
trivial on `Z ⊔ N`. Let `ψ` be a group homomorphism into the characters trivial on `Z ⊔ N`.
If its image has common kernel `Z ⊔ N`, finite abelian duality on `G ⧸ (Z ⊔ N)` shows that
every character trivial on `Z ⊔ N` is in the image of `ψ`. If the second representation is
isomorphic to its twist by each character in that image, then the two representations are
isomorphic.
-/

noncomputable section

namespace Langlands.Clifford

open Representation

universe uG uY uV uW

variable {G : Type uG} [Group G]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- If conjugation by `y` multiplies the action by the character `χ`, then the action of `y` is
an equivalence of the representation with its twist by `χ`. -/
def equivTwistOfConj (ρ : Representation ℂ G V) (y : G) (χ : G →* ℂˣ)
    (h : ∀ x, ρ (y * x * y⁻¹) = (χ x : ℂ) • ρ x) : ρ.Equiv (Langlands.twist χ ρ) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (ρ y) (ρ y⁻¹)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl))
    (fun x => by
      apply LinearMap.ext
      intro v
      change ρ y (ρ x v) = (χ x : ℂ) • ρ x (ρ y v)
      have hx := congrArg (fun f : Module.End ℂ V => f (ρ y v)) (h x)
      simp only [map_mul, Module.End.mul_apply, LinearMap.smul_apply] at hx
      rw [← hx, ← Module.End.mul_apply (ρ y⁻¹), ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply])

/-- Two irreducible representations with the same scalar action on a subgroup `Z`, whose
restrictions to a normal subgroup `N` of finite index containing every commutator admit a nonzero
intertwiner, are isomorphic if the image of a group homomorphism `ψ` into the character group
has common kernel `Z ⊔ N` and each character in the image gives a self-twist of the second
representation. -/
theorem nonempty_equiv_of_separating_twists (N Z : Subgroup G) [N.Normal] [N.FiniteIndex]
    [(Z ⊔ N).Normal] [(Z ⊔ N).FiniteIndex]
    (hcomm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N)
    {Y : Type uY} [Group Y] (ψ : Y →* G →* ℂˣ) (hψK : ∀ y, Z ⊔ N ≤ (ψ y).ker)
    (hsep : ∀ x : G, (∀ y, ψ y x = 1) → x ∈ Z ⊔ N)
    (ρ : Representation ℂ G V) (ρ' : Representation ℂ G W)
    (hρ : ρ.IsIrreducible) (hρ' : ρ'.IsIrreducible)
    (htwist : ∀ y, Nonempty (ρ'.Equiv (Langlands.twist (ψ y) ρ')))
    (ω : Z →* ℂˣ) (hω : ∀ (z : Z) (v : V), ρ z v = (ω z : ℂ) • v)
    (hω' : ∀ (z : Z) (w : W), ρ' z w = (ω z : ℂ) • w)
    (v : V) (hv : v ≠ 0)
    (P : IntertwiningMap (ρ.comp N.subtype) (ρ'.comp N.subtype)) (hP : P ≠ 0) :
    Nonempty (ρ.Equiv ρ') := by
  obtain ⟨χ, hχN, ⟨E⟩⟩ := exists_twist_equiv_of_finiteIndex N hcomm ρ ρ' hρ hρ' P hP
  have hχZ : ∀ z : Z, χ z = 1 := by
    intro z
    have h1 := Representation.IntertwiningMap.isIntertwining ρ (Langlands.twist χ ρ')
      E.toIntertwiningMap z v
    change E.toIntertwiningMap (ρ z v) = (χ z : ℂ) • ρ' z (E.toIntertwiningMap v) at h1
    rw [hω, map_smul, hω'] at h1
    have hEv : E.toIntertwiningMap v ≠ 0 := by
      change E v ≠ 0
      exact (map_ne_zero_iff E (EquivLike.injective E)).mpr hv
    have hw : (ω z : ℂ) • E.toIntertwiningMap v ≠ 0 := smul_ne_zero (ω z).ne_zero hEv
    have h2 : (1 : ℂ) • ((ω z : ℂ) • E.toIntertwiningMap v) =
        (χ z : ℂ) • ((ω z : ℂ) • E.toIntertwiningMap v) := by
      rw [one_smul]
      exact h1
    exact Units.ext (smul_left_injective ℂ hw h2).symm
  have hK : Z ⊔ N ≤ χ.ker := sup_le (fun z hz => hχZ ⟨z, hz⟩) hχN
  have hcommK : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ Z ⊔ N :=
    fun x y => (le_sup_right : N ≤ Z ⊔ N) (hcomm x y)
  obtain ⟨y, hy⟩ := CharacterSeparation.exists_eq_of_separating (Z ⊔ N) hcommK ψ hψK hsep χ hK
  obtain ⟨E'⟩ := htwist y
  rw [hy] at E'
  exact ⟨E.trans E'.symm⟩

end Langlands.Clifford
