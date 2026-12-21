import Langlands.Representation.Aubert.Twisted.Extension
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Clifford.FiniteIndexTwist
import Langlands.Representation.Twist.AlgebraProof
import Mathlib.GroupTheory.IndexNormal

/-! Representations of an index-two extension whose restriction to the subgroup
is irreducible or splits into two conjugate pieces. -/

noncomputable section

namespace Langlands.Aubert.Twisted

universe uX uV uW uY

namespace IndexTwo

variable {X : Type uX} [Group X] {H : Subgroup X} (D : IndexTwo H)

include D in
theorem index_eq_two : H.index = 2 :=
  Subgroup.index_eq_two_iff.mpr ⟨D.ε, fun b => by
    rcases D.mem_or b with hb | hb
    · exact Or.inr ⟨hb, D.mul_not_mem hb⟩
    · exact Or.inl ⟨hb, fun h => D.mul_not_mem h hb⟩⟩

include D in
theorem normal : H.Normal := Subgroup.normal_of_index_eq_two D.index_eq_two

include D in
theorem finiteIndex : H.FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr (by rw [D.index_eq_two]; norm_num)

theorem mem_of_character {x : X} (hx : D.character x = 1) : x ∈ H := by
  by_contra h
  rw [D.character_of_not_mem h, Units.ext_iff] at hx
  norm_num at hx

/-- A character of `X` trivial on `H` is trivial or the quotient character. -/
theorem character_eq_or (χ : X →* ℂˣ) (hχ : H ≤ χ.ker) : χ = 1 ∨ χ = D.character := by
  have hv : ((χ D.ε : ℂˣ) : ℂ) * (χ D.ε : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, D.mul_self, map_one, Units.val_one]
  have hval (x : X) (hx : x ∉ H) : ((χ x : ℂˣ) : ℂ) * (χ D.ε : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, MonoidHom.mem_ker.mp (hχ (D.mul_mem_of_not_mem hx)),
      Units.val_one]
  rcases mul_self_eq_one_iff.mp hv with h | h
  · left
    refine MonoidHom.ext fun x => Units.ext ?_
    by_cases hx : x ∈ H
    · rw [MonoidHom.mem_ker.mp (hχ hx)]
      rfl
    · have := hval x hx
      rw [h, mul_one] at this
      rw [this]
      rfl
  · right
    refine MonoidHom.ext fun x => Units.ext ?_
    by_cases hx : x ∈ H
    · rw [MonoidHom.mem_ker.mp (hχ hx), D.character_of_mem hx]
    · have := hval x hx
      rw [h, mul_neg_one, neg_eq_iff_eq_neg] at this
      rw [this, D.character_of_not_mem hx]
      rfl

section Maps

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ X V)

/-- A linear map intertwining the actions of `H` and of `ε` intertwines the
actions of `X`. -/
theorem map_of_epsilon {V' : Type uY} [AddCommGroup V'] [Module ℂ V']
    (σ' : Representation ℂ X V') (f : V →ₗ[ℂ] V')
    (hH : ∀ (g : H) (v : V), f (σ g v) = σ' g (f v))
    (hε : ∀ v, f (σ D.ε v) = σ' D.ε (f v)) (x : X) (v : V) : f (σ x v) = σ' x (f v) := by
  rcases D.mem_or x with hx | hx
  · exact hH ⟨x, hx⟩ v
  · have hxe : x = x * D.ε * D.ε := (D.mul_mul_self x).symm
    rw [hxe, map_mul σ (x * D.ε) D.ε, map_mul σ' (x * D.ε) D.ε, Module.End.mul_apply,
      Module.End.mul_apply]
    calc f (σ (x * D.ε) (σ D.ε v)) = σ' (x * D.ε) (f (σ D.ε v)) := hH ⟨x * D.ε, hx⟩ _
      _ = σ' (x * D.ε) (σ' D.ε (f v)) := by rw [hε]

/-- A submodule stable under `H` and under `ε` is a subrepresentation of `X`. -/
def subrepresentation (S : Submodule ℂ V) (hH : ∀ (g : H), ∀ v ∈ S, σ g v ∈ S)
    (hε : ∀ v ∈ S, σ D.ε v ∈ S) : Subrepresentation σ where
  toSubmodule := S
  apply_mem_toSubmodule x v hv := by
    rcases D.mem_or x with hx | hx
    · exact hH ⟨x, hx⟩ v hv
    · have h : σ x v = σ (x * D.ε) (σ D.ε v) := by
        rw [← Module.End.mul_apply, ← map_mul, D.mul_mul_self]
      rw [h]
      exact hH ⟨x * D.ε, hx⟩ _ (hε v hv)

/-- A representation of `X` with irreducible restriction to `H` is irreducible. -/
theorem isIrreducible_of_comp (h : Representation.IsIrreducible (σ.comp H.subtype)) : σ.IsIrreducible := by
  let r : Subrepresentation σ → Subrepresentation (σ.comp H.subtype) := fun Y =>
    ⟨Y.toSubmodule, fun g _ hv => Y.apply_mem_toSubmodule (g : X) hv⟩
  exact
    { exists_pair_ne := ⟨⊥, ⊤, fun e => bot_ne_top (α := Subrepresentation (σ.comp H.subtype))
        (Subrepresentation.ext
          (show (⊥ : Submodule ℂ V) = ⊤ from congrArg Subrepresentation.toSubmodule e))⟩
      eq_bot_or_eq_top := fun Y => (h.eq_bot_or_eq_top (r Y)).imp
        (fun e => Subrepresentation.ext
          (show Y.toSubmodule = ⊥ from congrArg Subrepresentation.toSubmodule e))
        (fun e => Subrepresentation.ext
          (show Y.toSubmodule = ⊤ from congrArg Subrepresentation.toSubmodule e)) }

/-- If the restriction to `H` is irreducible and admissible, the twist by the
quotient character is not isomorphic to the representation. -/
theorem not_equiv_twist [TopologicalSpace X]
    (hi : Representation.IsIrreducible (σ.comp H.subtype)) (ha : IsAdmissible (σ.comp H.subtype))
    (e : σ.Equiv (Langlands.twist D.character σ)) : False := by
  let f : Representation.IntertwiningMap (σ.comp H.subtype) (σ.comp H.subtype) :=
    { toLinearMap := e.toLinearEquiv.toLinearMap
      isIntertwining' := fun g => LinearMap.ext fun v => by
        have h := LinearMap.congr_fun (e.isIntertwining' (g : X)) v
        change e (σ (g : X) v) = (D.character (g : X) : ℂ) • σ (g : X) (e v) at h
        change e (σ (g : X) v) = σ (g : X) (e v)
        rw [h]
        rw [D.character_of_mem g.2, Units.val_one, one_smul] }
  obtain ⟨z, hz, _⟩ := admissibleSchur_scalarEndomorphism _ ha hi f
  have hs (v : V) : e v = z • v := by
    change f v = z • v
    rw [hz]
    rfl
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ H)
    (Representation.asModule (σ.comp H.subtype))
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have he : e (σ D.ε v) = -σ D.ε (e v) := by
    have h := LinearMap.congr_fun (e.isIntertwining' D.ε) v
    change e (σ D.ε v) = (D.character D.ε : ℂ) • σ D.ε (e v) at h
    rw [h]
    rw [D.character_of_not_mem D.not_mem, Units.val_neg, Units.val_one, neg_one_smul]
  have hp : e (σ D.ε v) = σ D.ε (e v) := by rw [hs, hs, map_smul]
  have hzv : σ D.ε (e v) = 0 := by
    have h := hp.symm.trans he
    have hz' : (2 : ℂ) • σ D.ε (e v) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp hz').resolve_left (by norm_num)
  apply hv
  apply e.injective
  change e v = e 0
  rw [map_zero, ← D.epsilon_epsilon σ (e v), hzv, map_zero]

/-- Two irreducible representations of `X` whose restrictions to `H` admit a
nonzero intertwiner are isomorphic up to the quotient character. -/
theorem equiv_or_equiv_twist {V' : Type uY} [AddCommGroup V'] [Module ℂ V']
    (τ : Representation ℂ X V') (hσ : σ.IsIrreducible) (hτ : τ.IsIrreducible)
    (P : Representation.IntertwiningMap (σ.comp H.subtype) (τ.comp H.subtype)) (hP : P ≠ 0) :
    Nonempty (σ.Equiv τ) ∨ Nonempty (σ.Equiv (Langlands.twist D.character τ)) := by
  have := D.normal
  have := D.finiteIndex
  have hcomm : ∀ x y : X, x * y * x⁻¹ * y⁻¹ ∈ H := fun x y => D.mem_of_character (by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm (D.character x),
      mul_inv_cancel, one_mul, mul_inv_cancel])
  obtain ⟨χ, hχ, ⟨e⟩⟩ := Clifford.exists_twist_equiv_of_finiteIndex H hcomm σ τ hσ hτ P hP
  rcases D.character_eq_or χ hχ with rfl | rfl
  · left
    rw [twist_one] at e
    exact ⟨e⟩
  · exact Or.inr ⟨e⟩

end Maps

section Column

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ X V)
variable {W : Type uW} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ H W}

/-- The map `(x, y) ↦ j x + σ(ε) (j y)` out of two copies of a representation of `H`. -/
def column (j : ρ.IntertwiningMap (σ.comp H.subtype)) : W × W →ₗ[ℂ] V :=
  j.toLinearMap.coprod (σ D.ε ∘ₗ j.toLinearMap)

theorem column_apply (j : ρ.IntertwiningMap (σ.comp H.subtype)) (x y : W) :
    D.column σ j (x, y) = j x + σ D.ε (j y) := rfl

theorem column_swap (j : ρ.IntertwiningMap (σ.comp H.subtype)) (x y : W) :
    σ D.ε (D.column σ j (x, y)) = D.column σ j (y, x) := by
  rw [column_apply, column_apply, map_add, D.epsilon_epsilon, add_comm]

/-- `H` acts on the first copy through `ρ` and on the second through `ρ ∘ θ`. -/
theorem column_act (j : ρ.IntertwiningMap (σ.comp H.subtype)) (g : H) (x y : W) :
    σ g (D.column σ j (x, y)) = D.column σ j (ρ g x, ρ (D.conjugation g) y) := by
  rw [column_apply, column_apply, map_add, j.isIntertwining, j.isIntertwining]
  change σ (g : X) (j x) + σ (g : X) (σ D.ε (j y)) =
    σ (g : X) (j x) + σ D.ε (σ (D.conjugation g : X) (j y))
  congr 1
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, conjugation_apply]
  congr 2
  simp only [mul_assoc, D.mul_self_assoc]

/-- The column of a nonzero map into an irreducible representation is surjective. -/
theorem column_surjective (hσ : σ.IsIrreducible) (j : ρ.IntertwiningMap (σ.comp H.subtype))
    (hj : j ≠ 0) : Function.Surjective (D.column σ j) := by
  let S := D.subrepresentation σ (LinearMap.range (D.column σ j))
    (by
      rintro g _ ⟨⟨x, y⟩, rfl⟩
      exact ⟨_, (D.column_act σ j g x y).symm⟩)
    (by
      rintro _ ⟨⟨x, y⟩, rfl⟩
      exact ⟨_, (D.column_swap σ j x y).symm⟩)
  rcases hσ.eq_bot_or_eq_top S with h | h
  · exfalso
    apply hj
    ext x
    have hx : j x ∈ S.toSubmodule := by
      refine ⟨(x, 0), ?_⟩
      change j x + σ D.ε (j 0) = j x
      rw [map_zero, map_zero, add_zero]
    rw [h] at hx
    exact (Submodule.mem_bot ℂ).mp hx
  · apply LinearMap.range_eq_top.mp
    change S.toSubmodule = ⊤
    rw [h]
    rfl

/-- If `ρ` is irreducible and the nonzero map `j` into the irreducible `σ` is not
surjective, the column is bijective: the restriction is `ρ ⊕ ρ ∘ θ`. -/
theorem column_bijective (hσ : σ.IsIrreducible) (hρ : ρ.IsIrreducible)
    (j : ρ.IntertwiningMap (σ.comp H.subtype)) (hj : j ≠ 0) (hn : ¬Function.Surjective j) :
    Function.Bijective (D.column σ j) := by
  have sur := D.column_surjective σ hσ j hj
  let S : Subrepresentation ρ :=
    { toSubmodule := (LinearMap.range (σ D.ε ∘ₗ j.toLinearMap)).comap j.toLinearMap
      apply_mem_toSubmodule := by
        rintro g x ⟨y, hy⟩
        refine ⟨ρ (D.conjugation g) y, ?_⟩
        change σ D.ε (j y) = j x at hy
        change σ D.ε (j (ρ (D.conjugation g) y)) = j (ρ g x)
        rw [j.isIntertwining, j.isIntertwining]
        change σ D.ε (σ (D.conjugation g : X) (j y)) = σ (g : X) (j x)
        rw [← hy, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
          conjugation_apply]
        congr 2
        simp only [mul_assoc, D.mul_self_assoc] }
  have hbot : S = ⊥ := by
    refine (hρ.eq_bot_or_eq_top S).resolve_right fun h => hn ?_
    intro v
    obtain ⟨⟨x, y⟩, rfl⟩ := sur v
    have hy : y ∈ S.toSubmodule := by rw [h]; exact Submodule.mem_top
    obtain ⟨z, hz⟩ := hy
    change σ D.ε (j z) = j y at hz
    refine ⟨x + z, ?_⟩
    change j (x + z) = j x + σ D.ε (j y)
    rw [map_add, ← hz, D.epsilon_epsilon]
  have inj := (Representation.IsIrreducible.injective_or_eq_zero j).resolve_right hj
  refine ⟨?_, sur⟩
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x, y⟩ h
  change j x + σ D.ε (j y) = 0 at h
  have hx : x ∈ S.toSubmodule := by
    refine ⟨-y, ?_⟩
    change σ D.ε (j (-y)) = j x
    rw [map_neg, map_neg, ← eq_neg_of_add_eq_zero_left h]
  rw [hbot] at hx
  have hx0 := (Submodule.mem_bot ℂ).mp hx
  rw [hx0, map_zero, zero_add] at h
  have hy0 : y = 0 := inj (by rw [← D.epsilon_epsilon σ (j y), h, map_zero, map_zero])
  rw [hx0, hy0]
  rfl

/-- With a bijective column, no nonzero map `e` of `W` satisfies
`e ∘ ρ(g) = ρ(θ g) ∘ e`, when `σ` is irreducible and admissible. -/
theorem eq_zero_of_column [TopologicalSpace X] (hσ : σ.IsIrreducible) (ha : IsAdmissible σ)
    (j : ρ.IntertwiningMap (σ.comp H.subtype)) (hb : Function.Bijective (D.column σ j))
    (e : W →ₗ[ℂ] W) (he : ∀ (g : H) (x : W), e (ρ g x) = ρ (D.conjugation g) (e x)) :
    e = 0 := by
  let c := LinearEquiv.ofBijective (D.column σ j) hb
  let B' : W × W →ₗ[ℂ] W × W := (e ∘ₗ LinearMap.snd ℂ W W).prod (e ∘ₗ LinearMap.fst ℂ W W)
  let B : V →ₗ[ℂ] V := c.toLinearMap ∘ₗ B' ∘ₗ c.symm.toLinearMap
  have hB (x y : W) : B (D.column σ j (x, y)) = D.column σ j (e y, e x) := by
    change c (B' (c.symm (c (x, y)))) = _
    rw [c.symm_apply_apply]
    rfl
  have hBH (g : H) (v : V) : B (σ g v) = σ g (B v) := by
    obtain ⟨⟨x, y⟩, rfl⟩ := hb.2 v
    rw [D.column_act σ j, hB, hB, D.column_act σ j, he, he, D.conjugation_conjugation]
  have hBε (v : V) : B (σ D.ε v) = σ D.ε (B v) := by
    obtain ⟨⟨x, y⟩, rfl⟩ := hb.2 v
    rw [D.column_swap σ j, hB, hB, D.column_swap σ j]
  let F : σ.IntertwiningMap σ :=
    { toLinearMap := B
      isIntertwining' := fun x => LinearMap.ext fun v => D.map_of_epsilon σ σ B hBH hBε x v }
  obtain ⟨z, hz, _⟩ := admissibleSchur_scalarEndomorphism σ ha hσ F
  ext w
  have h1 : B (D.column σ j (w, 0)) = z • D.column σ j (w, 0) := by
    change F _ = _
    rw [hz]
    rfl
  rw [hB, map_zero, ← map_smul] at h1
  have h2 := congrArg Prod.snd (hb.1 h1)
  simpa using h2

/-- A representation of `X` whose restriction is the sum of an irreducible
representation `ρ` of `H` and its conjugate, such that no nonzero map
`e ∘ ρ(g) = ρ(θ g) ∘ e` exists, is irreducible. -/
theorem isIrreducible_of_column (hρ : ρ.IsIrreducible)
    (j : ρ.IntertwiningMap (σ.comp H.subtype)) (hb : Function.Bijective (D.column σ j))
    (hno : ∀ e : W →ₗ[ℂ] W, (∀ (g : H) (x : W), e (ρ g x) = ρ (D.conjugation g) (e x)) →
      e = 0) :
    σ.IsIrreducible := by
  have : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) ρ.asModule
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hcw : D.column σ j (w, 0) ≠ 0 := fun h0 => hw (by
    have := hb.1 (h0.trans (map_zero (D.column σ j)).symm)
    exact congrArg Prod.fst this)
  refine
    { exists_pair_ne := ⟨⊥, ⊤, fun e => hcw ?_⟩
      eq_bot_or_eq_top := fun Y => ?_ }
  · have hm : D.column σ j (w, 0) ∈ (⊤ : Subrepresentation σ).toSubmodule := Submodule.mem_top
    rw [← e] at hm
    exact (Submodule.mem_bot ℂ).mp hm
  let S : Subrepresentation ρ :=
    { toSubmodule := Y.toSubmodule.comap (D.column σ j ∘ₗ LinearMap.inl ℂ W W)
      apply_mem_toSubmodule := by
        intro g x hx
        have hx' : D.column σ j (x, 0) ∈ Y.toSubmodule := hx
        have h := Y.apply_mem_toSubmodule (g : X) hx'
        rw [D.column_act σ j, map_zero] at h
        exact h }
  have hS (x : W) : x ∈ S.toSubmodule ↔ D.column σ j (x, 0) ∈ Y.toSubmodule := Iff.rfl
  rcases hρ.eq_bot_or_eq_top S with hS0 | hS0
  · left
    have h1 (x : W) (hx : D.column σ j (x, 0) ∈ Y.toSubmodule) : x = 0 := by
      have hx' : x ∈ S.toSubmodule := hx
      rw [hS0] at hx'
      exact (Submodule.mem_bot ℂ).mp hx'
    have h2 (y : W) (hy : D.column σ j (0, y) ∈ Y.toSubmodule) : y = 0 := by
      apply h1
      have h := Y.apply_mem_toSubmodule D.ε hy
      rwa [D.column_swap] at h
    let Γ : Subrepresentation ρ :=
      { toSubmodule := (Y.toSubmodule.comap (D.column σ j)).map (LinearMap.fst ℂ W W)
        apply_mem_toSubmodule := by
          rintro g _ ⟨⟨x, y⟩, hp, rfl⟩
          refine ⟨(ρ g x, ρ (D.conjugation g) y), ?_, rfl⟩
          change D.column σ j (ρ g x, ρ (D.conjugation g) y) ∈ Y.toSubmodule
          rw [← D.column_act σ j]
          exact Y.apply_mem_toSubmodule (g : X) hp }
    rcases hρ.eq_bot_or_eq_top Γ with hΓ | hΓ
    · apply Subrepresentation.ext
      change Y.toSubmodule = ⊥
      rw [Submodule.eq_bot_iff]
      intro v hv
      obtain ⟨⟨x, y⟩, rfl⟩ := hb.2 v
      have hx : x ∈ Γ.toSubmodule := ⟨(x, y), hv, rfl⟩
      rw [hΓ] at hx
      have hx0 : x = 0 := (Submodule.mem_bot ℂ).mp hx
      subst hx0
      rw [h2 y hv]
      exact map_zero (D.column σ j)
    · exfalso
      have hex (x : W) : ∃ y, D.column σ j (x, y) ∈ Y.toSubmodule := by
        have hx : x ∈ Γ.toSubmodule := by rw [hΓ]; exact Submodule.mem_top
        obtain ⟨⟨x', y⟩, hp, hx'⟩ := hx
        change x' = x at hx'
        subst hx'
        exact ⟨y, hp⟩
      have huniq (x y y' : W) (h : D.column σ j (x, y) ∈ Y.toSubmodule)
          (h' : D.column σ j (x, y') ∈ Y.toSubmodule) : y = y' := by
        have hd := Y.toSubmodule.sub_mem h h'
        rw [← map_sub, Prod.mk_sub_mk, sub_self] at hd
        exact sub_eq_zero.mp (h2 _ hd)
      choose f hf using hex
      let e : W →ₗ[ℂ] W :=
        { toFun := f
          map_add' := fun x x' => huniq _ _ _ (hf (x + x')) (by
            have h := Y.toSubmodule.add_mem (hf x) (hf x')
            rwa [← map_add, Prod.mk_add_mk] at h)
          map_smul' := fun r x => huniq _ _ _ (hf (r • x)) (by
            have h := Y.toSubmodule.smul_mem r (hf x)
            rwa [← map_smul, Prod.smul_mk] at h) }
      have he (g : H) (x : W) : e (ρ g x) = ρ (D.conjugation g) (e x) := by
        refine huniq _ _ _ (hf (ρ g x)) ?_
        have h := Y.apply_mem_toSubmodule (g : X) (hf x)
        rwa [D.column_act σ j] at h
      have he0 := hno e he
      apply hw
      apply h1
      have hfw : f w = 0 := by
        change e w = 0
        rw [he0]
        rfl
      have h := hf w
      rwa [hfw] at h
  · right
    apply Subrepresentation.ext
    change Y.toSubmodule = ⊤
    rw [Submodule.eq_top_iff']
    intro v
    obtain ⟨⟨x, y⟩, rfl⟩ := hb.2 v
    have hx : D.column σ j (x, 0) ∈ Y.toSubmodule := by
      have hx' : x ∈ S.toSubmodule := by rw [hS0]; exact Submodule.mem_top
      exact hx'
    have hy : D.column σ j (0, y) ∈ Y.toSubmodule := by
      have hy' : y ∈ S.toSubmodule := by rw [hS0]; exact Submodule.mem_top
      have hy'' : D.column σ j (y, 0) ∈ Y.toSubmodule := hy'
      have h := Y.apply_mem_toSubmodule D.ε hy''
      rwa [D.column_swap] at h
    have h := Y.toSubmodule.add_mem hx hy
    rwa [← map_add, Prod.mk_add_mk, add_zero, zero_add] at h

/-- With a bijective column, the representation is isomorphic to its twist by the
quotient character: change the sign on the second copy. -/
def twistEquiv (j : ρ.IntertwiningMap (σ.comp H.subtype))
    (hb : Function.Bijective (D.column σ j)) : σ.Equiv (Langlands.twist D.character σ) :=
  let c := LinearEquiv.ofBijective (D.column σ j) hb
  let J : (W × W) ≃ₗ[ℂ] (W × W) := LinearEquiv.prodCongr (LinearEquiv.refl ℂ W) (LinearEquiv.neg ℂ)
  Representation.Equiv.mk (c.symm.trans (J.trans c)) fun x => LinearMap.ext fun v => by
    have hc (p : W × W) : c.symm (D.column σ j p) = p := c.symm_apply_apply p
    have key (x y : W) : (c.symm.trans (J.trans c)) (D.column σ j (x, y)) =
        D.column σ j (x, -y) := by
      change c (J (c.symm (D.column σ j (x, y)))) = _
      rw [hc]
      rfl
    change (c.symm.trans (J.trans c)) (σ x v) =
      Langlands.twist D.character σ x ((c.symm.trans (J.trans c)) v)
    refine D.map_of_epsilon σ (Langlands.twist D.character σ)
      (c.symm.trans (J.trans c)).toLinearMap (fun g v => ?_) (fun v => ?_) x v
    · obtain ⟨⟨a, b⟩, rfl⟩ := hb.2 v
      change (c.symm.trans (J.trans c)) (σ (g : X) (D.column σ j (a, b))) =
        (D.character (g : X) : ℂ) • σ (g : X) ((c.symm.trans (J.trans c)) (D.column σ j (a, b)))
      rw [D.column_act σ j, key, key, D.character_of_mem g.2, Units.val_one, one_smul,
        D.column_act σ j]
      simp only [map_neg]
    · obtain ⟨⟨a, b⟩, rfl⟩ := hb.2 v
      change (c.symm.trans (J.trans c)) (σ D.ε (D.column σ j (a, b))) =
        (D.character D.ε : ℂ) • σ D.ε ((c.symm.trans (J.trans c)) (D.column σ j (a, b)))
      rw [D.column_swap σ j, key, key, D.character_of_not_mem D.not_mem, Units.val_neg,
        Units.val_one, neg_one_smul, D.column_swap σ j]
      simp only [column_apply, map_neg]
      abel

end Column

end IndexTwo

end Langlands.Aubert.Twisted
