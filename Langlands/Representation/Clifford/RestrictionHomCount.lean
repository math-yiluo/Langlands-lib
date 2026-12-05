import Langlands.Representation.Clifford.TwistSeparation

/-!
# Intertwiners of restrictions to a normal subgroup with abelian quotient

A complex representation of a finite abelian group is the direct sum of its eigenspaces for the
characters of the group; the projection onto the `χ`-eigenspace averages the twisted action.

Let `N` be a normal subgroup of `G` containing every commutator and `Z` a subgroup such that
`Z ⊔ N` has finite index. The group `G` acts by conjugation on the intertwiners between the
restrictions to `N` of two representations of `G`. If both representations act on `Z` by the
same scalars, this action factors through the finite abelian group `G ⧸ (Z ⊔ N)`, and the
eigenspace of a character `χ` consists of the intertwiners of representations of `G` into the
twist by `χ⁻¹`. If the target is isomorphic to its twists by all characters trivial on `Z ⊔ N`,
the space of intertwiners of the restrictions is therefore a direct sum of `[G : Z ⊔ N]` copies of
the space of intertwiners of representations of `G`. No finiteness of dimension is assumed.
-/

noncomputable section

namespace Langlands.Clifford

open Representation

universe uA uE uG uV uW uV' uY

section CharacterDecomposition

/-- The sum of the values of a complex character of a finite group is the order of the group for
the trivial character and zero otherwise. -/
theorem sum_character_val {B : Type uA} [Group B] [Fintype B] (ψ : B →* ℂˣ)
    [Decidable (ψ = 1)] :
    ∑ b : B, ((ψ b : ℂˣ) : ℂ) = if ψ = 1 then (Fintype.card B : ℂ) else 0 := by
  by_cases hψ : ψ = 1
  · simp [hψ]
  · rw [ite_eq_right hψ]
    refine sum_hom_units_eq_zero ((Units.coeHom ℂ).comp ψ) fun h => hψ ?_
    ext b
    simpa using DFunLike.congr_fun h b

variable {A : Type uA} [CommGroup A] [Fintype A] {E : Type uE} [AddCommGroup E] [Module ℂ E]
  (π : Representation ℂ A E)

/-- The complex characters of a finite abelian group are as many as its elements. -/
theorem card_characters_eq : Nat.card (A →* ℂˣ) = Nat.card A := by
  have : NeZero ((Monoid.exponent A : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ

/-- A finite abelian group has finitely many complex characters. -/
theorem finite_characters : Finite (A →* ℂˣ) := by
  have h : 0 < Nat.card (A →* ℂˣ) := by
    rw [card_characters_eq]
    exact Nat.card_pos
  exact (Nat.card_pos_iff.mp h).2

/-- The sum over all complex characters of their values at an element is the order of the group
at the identity and zero elsewhere. -/
theorem sum_characters_apply [Fintype (A →* ℂˣ)] [DecidableEq A] (a : A) :
    ∑ χ : A →* ℂˣ, ((χ a : ℂˣ) : ℂ) = if a = 1 then (Fintype.card A : ℂ) else 0 := by
  classical
  have : NeZero ((Monoid.exponent A : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  let ev : (A →* ℂˣ) →* ℂˣ :=
    { toFun := fun χ => χ a
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have h := sum_character_val ev
  have hiff : ev = 1 ↔ a = 1 := by
    constructor
    · intro he
      refine (CommGroup.forall_apply_eq_apply_iff A (M := ℂ)).mp fun χ => ?_
      rw [map_one]
      exact DFunLike.congr_fun he χ
    · rintro rfl
      exact MonoidHom.ext fun χ => map_one χ
  have hcard : (Fintype.card (A →* ℂˣ) : ℂ) = (Fintype.card A : ℂ) := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, card_characters_eq]
  change ∑ χ : A →* ℂˣ, ((ev χ : ℂˣ) : ℂ) = _
  rw [h]
  by_cases ha : a = 1
  · rw [ite_eq_left (hiff.mpr ha), ite_eq_left ha, hcard]
  · rw [ite_eq_right (fun he => ha (hiff.mp he)), ite_eq_right ha]

/-- The vectors on which the finite abelian group acts through the character `χ`. -/
def characterEigenspace (χ : A →* ℂˣ) : Submodule ℂ E where
  carrier := {x | ∀ a, π a x = (χ a : ℂ) • x}
  add_mem' {x y} hx hy a := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, hx a, hy a, smul_add]
  zero_mem' a := by simp
  smul_mem' c x hx a := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [map_smul, hx a, smul_comm]

omit [Fintype A] in
theorem mem_characterEigenspace {χ : A →* ℂˣ} {x : E} :
    x ∈ characterEigenspace π χ ↔ ∀ a, π a x = (χ a : ℂ) • x := Iff.rfl

/-- The averaging projection onto the `χ`-eigenspace. -/
def characterProjection (χ : A →* ℂˣ) : E →ₗ[ℂ] E :=
  (Fintype.card A : ℂ)⁻¹ • ∑ a : A, ((χ a⁻¹ : ℂˣ) : ℂ) • π a

theorem characterProjection_apply (χ : A →* ℂˣ) (x : E) :
    characterProjection π χ x =
      (Fintype.card A : ℂ)⁻¹ • ∑ a : A, (((χ a⁻¹ : ℂˣ) : ℂ) • π a x : E) := by
  simp [characterProjection]

theorem characterProjection_mem (χ : A →* ℂˣ) (x : E) :
    characterProjection π χ x ∈ characterEigenspace π χ := by
  intro b
  have hsum : π b (∑ a : A, (((χ a⁻¹ : ℂˣ) : ℂ) • π a x : E)) =
      ((χ b : ℂˣ) : ℂ) • ∑ a : A, (((χ a⁻¹ : ℂˣ) : ℂ) • π a x : E) := by
    rw [map_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft b)
      (fun a => π b (((χ a⁻¹ : ℂˣ) : ℂ) • π a x))
      (fun c => ((χ b : ℂˣ) : ℂ) • (((χ c⁻¹ : ℂˣ) : ℂ) • π c x)) fun a => ?_
    have hχ : ((χ b : ℂˣ) : ℂ) * ((χ (b * a)⁻¹ : ℂˣ) : ℂ) = ((χ a⁻¹ : ℂˣ) : ℂ) := by
      rw [← Units.val_mul, ← map_mul]
      congr 2
      rw [mul_inv_rev, mul_comm a⁻¹ b⁻¹, mul_inv_cancel_left]
    change π b (((χ a⁻¹ : ℂˣ) : ℂ) • π a x) =
      ((χ b : ℂˣ) : ℂ) • (((χ (b * a)⁻¹ : ℂˣ) : ℂ) • π (b * a) x)
    rw [smul_smul, hχ, map_smul, map_mul π b a, Module.End.mul_apply]
  rw [characterProjection_apply, map_smul, hsum]
  exact smul_comm _ _ _

theorem characterProjection_apply_of_mem [DecidableEq (A →* ℂˣ)] (χ χ' : A →* ℂˣ) {x : E}
    (hx : x ∈ characterEigenspace π χ') :
    characterProjection π χ x = if χ' = χ then x else 0 := by
  classical
  rw [characterProjection_apply]
  have h : ∀ a, ((χ a⁻¹ : ℂˣ) : ℂ) • π a x = (((χ⁻¹ * χ') a : ℂˣ) : ℂ) • x := by
    intro a
    rw [hx a, smul_smul, ← Units.val_mul, MonoidHom.mul_apply, MonoidHom.inv_apply, map_inv]
  simp_rw [h, ← Finset.sum_smul, sum_character_val]
  by_cases hc : χ' = χ
  · rw [ite_eq_left (by rw [hc]; exact inv_mul_cancel χ), ite_eq_left hc, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  · rw [ite_eq_right (fun h => hc (inv_mul_eq_one.mp h).symm), ite_eq_right hc, zero_smul, smul_zero]

theorem sum_characterProjection [Fintype (A →* ℂˣ)] (x : E) :
    ∑ χ : A →* ℂˣ, characterProjection π χ x = x := by
  classical
  simp_rw [characterProjection_apply, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_characters_apply, inv_eq_one, ite_smul, zero_smul,
    Finset.sum_ite_eq' Finset.univ (1 : A), ite_eq_left (Finset.mem_univ _), map_one,
    Module.End.one_apply, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

/-- A complex representation of a finite abelian group is the direct sum of its eigenspaces for
the characters of the group. -/
def characterDecomposition [Fintype (A →* ℂˣ)] [DecidableEq (A →* ℂˣ)] :
    E ≃ₗ[ℂ] ((χ : A →* ℂˣ) → characterEigenspace π χ) where
  toFun x χ := ⟨characterProjection π χ x, characterProjection_mem π χ x⟩
  map_add' x y := by
    funext χ
    apply Subtype.ext
    simp
  map_smul' c x := by
    funext χ
    apply Subtype.ext
    simp
  invFun f := ∑ χ, (f χ : E)
  left_inv x := sum_characterProjection π x
  right_inv f := by
    funext χ
    apply Subtype.ext
    change characterProjection π χ (∑ χ', (f χ' : E)) = f χ
    rw [map_sum]
    simp_rw [characterProjection_apply_of_mem π χ _ (f _).2]
    simp

end CharacterDecomposition

section Restriction

variable {G : Type uG} [Group G] (N : Subgroup G) [N.Normal]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

/-- Conjugating an intertwiner of the restrictions to a normal subgroup `N` by an element of
`G`. -/
def restrictedConjugate (g : G) (T : IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype)) :
    IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype) where
  toLinearMap := σ g ∘ₗ T.toLinearMap ∘ₗ ρ g⁻¹
  isIntertwining' n := by
    apply LinearMap.ext
    intro v
    change σ g (T (ρ g⁻¹ (ρ n v))) = σ n (σ g (T (ρ g⁻¹ v)))
    have hn : g⁻¹ * (n : G) * g ∈ N := Subgroup.Normal.conj_mem' ‹N.Normal› (n : G) n.2 g
    have h := IntertwiningMap.isIntertwining _ _ T ⟨_, hn⟩ (ρ g⁻¹ v)
    change T (ρ (g⁻¹ * n * g) (ρ g⁻¹ v)) = σ (g⁻¹ * n * g) (T (ρ g⁻¹ v)) at h
    rw [← Module.End.mul_apply (ρ _), ← map_mul,
      show g⁻¹ * (n : G) * g * g⁻¹ = g⁻¹ * n by group, map_mul, Module.End.mul_apply] at h
    rw [h, ← Module.End.mul_apply (σ g), ← map_mul, ← Module.End.mul_apply (σ n), ← map_mul,
      show g * (g⁻¹ * (n : G) * g) = n * g by group]

theorem restrictedConjugate_apply (g : G)
    (T : IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype)) (v : V) :
    restrictedConjugate N ρ σ g T v = σ g (T (ρ g⁻¹ v)) := rfl

/-- The action of `G` by conjugation on the intertwiners of the restrictions to a normal
subgroup. -/
def restrictedConjugation :
    Representation ℂ G (IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype)) where
  toFun g :=
    { toFun := restrictedConjugate N ρ σ g
      map_add' T T' := IntertwiningMap.ext (LinearMap.ext fun v => by
        change σ g (T (ρ g⁻¹ v) + T' (ρ g⁻¹ v)) = σ g (T (ρ g⁻¹ v)) + σ g (T' (ρ g⁻¹ v))
        rw [map_add])
      map_smul' c T := IntertwiningMap.ext (LinearMap.ext fun v => by
        change σ g ((c • T) (ρ g⁻¹ v)) = c • σ g (T (ρ g⁻¹ v))
        rw [IntertwiningMap.smul_apply, map_smul]) }
  map_one' := LinearMap.ext fun T => IntertwiningMap.ext (LinearMap.ext fun v => by
    change σ 1 (T (ρ 1⁻¹ v)) = T v
    simp)
  map_mul' g h := LinearMap.ext fun T => IntertwiningMap.ext (LinearMap.ext fun v => by
    change σ (g * h) (T (ρ (g * h)⁻¹ v)) = σ g (σ h (T (ρ h⁻¹ (ρ g⁻¹ v))))
    rw [mul_inv_rev, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply])

theorem restrictedConjugation_apply (g : G)
    (T : IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype)) (v : V) :
    restrictedConjugation N ρ σ g T v = σ g (T (ρ g⁻¹ v)) := rfl

/-- Elements of `N` act trivially by conjugation on intertwiners of the restrictions to `N`. -/
theorem restrictedConjugation_of_mem {n : G} (hn : n ∈ N) :
    restrictedConjugation N ρ σ n = 1 := by
  refine LinearMap.ext fun T => IntertwiningMap.ext (LinearMap.ext fun v => ?_)
  change σ n (T (ρ n⁻¹ v)) = T v
  have h := IntertwiningMap.isIntertwining _ _ T ⟨n, hn⟩ (ρ n⁻¹ v)
  change T (ρ n (ρ n⁻¹ v)) = σ n (T (ρ n⁻¹ v)) at h
  rw [← h, Representation.self_inv_apply]

/-- A subgroup acting by the same scalars on both representations acts trivially by
conjugation on intertwiners of the restrictions. -/
theorem restrictedConjugation_of_scalar (Z : Subgroup G) (ω : Z →* ℂˣ)
    (hω : ∀ (z : Z) (v : V), ρ z v = (ω z : ℂ) • v)
    (hω' : ∀ (z : Z) (w : W), σ z w = (ω z : ℂ) • w) (z : Z) :
    restrictedConjugation N ρ σ z = 1 := by
  refine LinearMap.ext fun T => IntertwiningMap.ext (LinearMap.ext fun v => ?_)
  change σ z (T (ρ (z : G)⁻¹ v)) = T v
  rw [← Subgroup.coe_inv, hω, map_smul, hω', smul_smul, ← Units.val_mul, ← map_mul,
    mul_inv_cancel, map_one, Units.val_one, one_smul]

variable (Z : Subgroup G) [(Z ⊔ N).Normal]

omit [(Z ⊔ N).Normal] in
/-- The conjugation action is trivial on `Z ⊔ N` when `Z` acts by the same scalars on both
representations. -/
theorem isTrivial_restrictedConjugation (ω : Z →* ℂˣ)
    (hω : ∀ (z : Z) (v : V), ρ z v = (ω z : ℂ) • v)
    (hω' : ∀ (z : Z) (w : W), σ z w = (ω z : ℂ) • w) :
    IsTrivial ((restrictedConjugation N ρ σ).comp (Z ⊔ N).subtype) := by
  have hle : Z ⊔ N ≤ (restrictedConjugation N ρ σ).ker :=
    sup_le (fun z hz => restrictedConjugation_of_scalar N ρ σ Z ω hω hω' ⟨z, hz⟩)
      (fun n hn => restrictedConjugation_of_mem N ρ σ hn)
  exact ⟨fun g => hle g.2⟩

variable (hcomm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N)

/-- The commutative group structure on `G ⧸ (Z ⊔ N)`. -/
abbrev supQuotientCommGroup : CommGroup (G ⧸ (Z ⊔ N)) :=
  CharacterSeparation.quotientCommGroup (Z ⊔ N)
    (fun x y => (le_sup_right : N ≤ Z ⊔ N) (hcomm x y))

/-- An intertwiner of the restrictions in the `χ`-eigenspace of the conjugation action is an
intertwiner of representations of `G` into the twist by `χ⁻¹`, and conversely. -/
def eigenIntertwiningEquiv (χ : G →* ℂˣ) (hχ : N ≤ χ.ker) :
    {T : IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype) //
        ∀ g, restrictedConjugation N ρ σ g T = (χ g : ℂ) • T} ≃
      ρ.IntertwiningMap (Langlands.twist χ⁻¹ σ) where
  toFun T :=
    { toLinearMap := T.1.toLinearMap
      isIntertwining' := fun g => LinearMap.ext fun v => by
        have h := congrArg (fun S : IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype) =>
          S (ρ g v)) (T.2 g)
        change σ g (T.1 (ρ g⁻¹ (ρ g v))) = (χ g : ℂ) • T.1 (ρ g v) at h
        rw [Representation.inv_self_apply] at h
        change T.1 (ρ g v) = ((χ⁻¹ g : ℂˣ) : ℂ) • σ g (T.1 v)
        rw [h, smul_smul, MonoidHom.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          one_smul] }
  invFun S :=
    ⟨{ toLinearMap := S.toLinearMap
       isIntertwining' := fun n => LinearMap.ext fun v => by
        change S (ρ n v) = σ n (S v)
        rw [IntertwiningMap.isIntertwining ρ (Langlands.twist χ⁻¹ σ) S n v]
        change ((χ⁻¹ n : ℂˣ) : ℂ) • σ n (S v) = σ n (S v)
        rw [MonoidHom.inv_apply, show χ n = 1 from hχ n.2, inv_one, Units.val_one, one_smul] },
      fun g => IntertwiningMap.ext (LinearMap.ext fun v => by
        change σ g (S (ρ g⁻¹ v)) = (χ g : ℂ) • S v
        rw [IntertwiningMap.isIntertwining ρ (Langlands.twist χ⁻¹ σ) S g⁻¹ v]
        change σ g (((χ⁻¹ g⁻¹ : ℂˣ) : ℂ) • σ g⁻¹ (S v)) = (χ g : ℂ) • S v
        rw [map_smul, Representation.self_inv_apply, MonoidHom.inv_apply, map_inv, inv_inv])⟩
  left_inv T := rfl
  right_inv S := rfl

/-- An equivalence of target representations gives a linear equivalence of intertwiners. -/
def intertwiningMapCongrRight {W' : Type uV'} [AddCommGroup W'] [Module ℂ W']
    {σ' : Representation ℂ G W'} (e : σ.Equiv σ') :
    ρ.IntertwiningMap σ ≃ₗ[ℂ] ρ.IntertwiningMap σ' where
  toFun f := e.toIntertwiningMap.comp f
  invFun f := e.symm.toIntertwiningMap.comp f
  map_add' f f' := IntertwiningMap.ext (LinearMap.ext fun v => map_add e (f v) (f' v))
  map_smul' c f := IntertwiningMap.ext (LinearMap.ext fun v => map_smul e c (f v))
  left_inv f := IntertwiningMap.ext (LinearMap.ext fun v => e.symm_apply_apply (f v))
  right_inv f := IntertwiningMap.ext (LinearMap.ext fun v => e.apply_symm_apply (f v))

variable [(Z ⊔ N).FiniteIndex]

omit [N.Normal] in
include hcomm in
/-- A representation isomorphic to its twists by a family of characters trivial on `Z ⊔ N` whose
common kernel is `Z ⊔ N` is isomorphic to its twists by all characters trivial on `Z ⊔ N`. -/
theorem nonempty_equiv_twist_of_separating {Y : Type uY} [Group Y] (ψ : Y →* G →* ℂˣ)
    (hψK : ∀ y, Z ⊔ N ≤ (ψ y).ker) (hsep : ∀ x : G, (∀ y, ψ y x = 1) → x ∈ Z ⊔ N)
    (htwist : ∀ y, Nonempty (σ.Equiv (Langlands.twist (ψ y) σ))) (χ : G →* ℂˣ)
    (hχ : Z ⊔ N ≤ χ.ker) : Nonempty (σ.Equiv (Langlands.twist χ σ)) := by
  obtain ⟨y, rfl⟩ := CharacterSeparation.exists_eq_of_separating (Z ⊔ N)
    (fun x y => (le_sup_right : N ≤ Z ⊔ N) (hcomm x y)) ψ hψK hsep χ hχ
  exact htwist y

include hcomm in
/-- Let `N` be a normal subgroup of `G` containing every commutator and `Z` a subgroup with
`Z ⊔ N` of finite index, acting by the same scalars on `ρ` and `σ`. If `σ` is isomorphic to its
twists by all characters of `G` trivial on `Z ⊔ N`, the intertwiners between the restrictions
of `ρ` and `σ` to `N` form a direct sum of `[G : Z ⊔ N]` copies of the intertwiners from `ρ`
to `σ`. -/
theorem nonempty_restriction_intertwiningMap_equiv (ω : Z →* ℂˣ)
    (hω : ∀ (z : Z) (v : V), ρ z v = (ω z : ℂ) • v)
    (hω' : ∀ (z : Z) (w : W), σ z w = (ω z : ℂ) • w)
    (htwist : ∀ χ : G →* ℂˣ, Z ⊔ N ≤ χ.ker → Nonempty (σ.Equiv (Langlands.twist χ σ))) :
    Nonempty (IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype) ≃ₗ[ℂ]
      (Fin (Z ⊔ N).index → ρ.IntertwiningMap σ)) := by
  classical
  let K := Z ⊔ N
  let : CommGroup (G ⧸ K) := supQuotientCommGroup N Z hcomm
  let : Fintype (G ⧸ K) := Fintype.ofFinite _
  let : Fintype (G ⧸ K →* ℂˣ) := @Fintype.ofFinite _ finite_characters
  have := isTrivial_restrictedConjugation N ρ σ Z ω hω hω'
  let π : Representation ℂ (G ⧸ K) _ := Representation.ofQuotient (restrictedConjugation N ρ σ) K
  let lift : (G ⧸ K →* ℂˣ) → (G →* ℂˣ) := fun χ => χ.comp (QuotientGroup.mk' K)
  have hlift : ∀ χ, K ≤ (lift χ).ker := fun χ g hg => by
    change χ (QuotientGroup.mk g) = 1
    rw [(QuotientGroup.eq_one_iff g).mpr hg, map_one]
  have hlinv : ∀ χ, K ≤ (lift χ)⁻¹.ker := fun χ g hg => by
    change (lift χ g)⁻¹ = 1
    rw [hlift χ hg, inv_one]
  -- the eigenspace of `χ` is the space of intertwiners into the twist by `χ⁻¹`
  let eχ : ∀ χ : G ⧸ K →* ℂˣ, characterEigenspace π χ ≃ₗ[ℂ] ρ.IntertwiningMap σ := fun χ =>
    let e0 : characterEigenspace π χ ≃ ρ.IntertwiningMap (Langlands.twist (lift χ)⁻¹ σ) :=
      { toFun := fun T => eigenIntertwiningEquiv N ρ σ (lift χ)
          (le_trans le_sup_right (hlift χ)) ⟨T.1, fun g => T.2 (QuotientGroup.mk g)⟩
        invFun := fun S => ⟨((eigenIntertwiningEquiv N ρ σ (lift χ)
          (le_trans le_sup_right (hlift χ))).symm S).1, fun q => by
            obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
            exact ((eigenIntertwiningEquiv N ρ σ (lift χ)
              (le_trans le_sup_right (hlift χ))).symm S).2 g⟩
        left_inv := fun T => rfl
        right_inv := fun S => rfl }
    let e1 : characterEigenspace π χ ≃ₗ[ℂ] ρ.IntertwiningMap (Langlands.twist (lift χ)⁻¹ σ) :=
      { e0 with
        map_add' := fun T T' => rfl
        map_smul' := fun c T => rfl }
    e1.trans (intertwiningMapCongrRight ρ (Langlands.twist (lift χ)⁻¹ σ)
      (Classical.choice (htwist (lift χ)⁻¹ (hlinv χ))).symm)
  have hcard : Fintype.card (G ⧸ K →* ℂˣ) = K.index := by
    rw [Fintype.card_eq_nat_card, card_characters_eq]
    rfl
  exact ⟨(characterDecomposition π).trans ((LinearEquiv.piCongrRight eχ).trans
    (LinearEquiv.funCongrLeft ℂ _ (Fintype.equivFinOfCardEq hcard).symm))⟩

include hcomm in
/-- The dimension count of `nonempty_restriction_intertwiningMap_equiv`: the intertwiners of the
restrictions have dimension `[G : Z ⊔ N]` times the dimension of the intertwiners of
representations of `G`, provided the latter is finite. -/
theorem finrank_restriction_intertwiningMap (ω : Z →* ℂˣ)
    (hω : ∀ (z : Z) (v : V), ρ z v = (ω z : ℂ) • v)
    (hω' : ∀ (z : Z) (w : W), σ z w = (ω z : ℂ) • w)
    (htwist : ∀ χ : G →* ℂˣ, Z ⊔ N ≤ χ.ker → Nonempty (σ.Equiv (Langlands.twist χ σ)))
    [FiniteDimensional ℂ (ρ.IntertwiningMap σ)] :
    Module.finrank ℂ (IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype)) =
      (Z ⊔ N).index * Module.finrank ℂ (ρ.IntertwiningMap σ) := by
  obtain ⟨e⟩ := nonempty_restriction_intertwiningMap_equiv N ρ σ Z hcomm ω hω hω' htwist
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

end Restriction

end Langlands.Clifford
