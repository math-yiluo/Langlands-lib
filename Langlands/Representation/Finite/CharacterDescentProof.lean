import Langlands.Representation.Finite.CharacterDescent

/-! # Descent of character spaces and independence of refinement -/

namespace Langlands.FiniteCharacter

universe w u u' u'' v v' v''

variable {K : Type w} [Field K] {G : Type u} [Group G] {H : Type u'} [Group H]
  {V : Type v} [AddCommGroup V] [Module K V] {W : Type v'} [AddCommGroup W] [Module K W]
  {q : H →* G} {ρ : Representation K G V} {τ : Representation K H W} {j : V →ₗ[K] W}

namespace IsInvariantPullback

variable (D : IsInvariantPullback q ρ τ j) (χ : G →* Kˣ)

theorem mem_range_iff (D : IsInvariantPullback q ρ τ j) (w : W) :
    w ∈ LinearMap.range j ↔ ∀ h, q h = 1 → τ h w = w := by
  rw [D.range_eq, Representation.mem_invariants]
  exact ⟨fun H h hh => H ⟨h, hh⟩, fun H h => H h h.property⟩

theorem bijective_pull : Function.Bijective (D.pull χ) := by
  constructor
  · intro x y h
    exact Subtype.ext (D.injective (congrArg Subtype.val h))
  · intro w
    have hw : (w : W) ∈ LinearMap.range j := by
      apply (D.mem_range_iff w).mpr
      intro h hh
      rw [LieKolchin.mem_weightSpace.mp w.property h, MonoidHom.comp_apply, hh, map_one,
        Units.val_one, one_smul]
    obtain ⟨v, hv⟩ := hw
    refine ⟨⟨v, LieKolchin.mem_weightSpace.mpr ?_⟩, Subtype.ext hv⟩
    intro g
    obtain ⟨h, rfl⟩ := D.surjective g
    apply D.injective
    rw [D.equivariant, map_smul, hv, LieKolchin.mem_weightSpace.mp w.property h]
    rfl

/-- Pullback on the character space. Its inverse descends a vector to the quotient. -/
noncomputable def equiv : space ρ χ ≃ₗ[K] space τ (χ.comp q) :=
  LinearEquiv.ofBijective (D.pull χ) (D.bijective_pull χ)

theorem equiv_apply (v : space ρ χ) : (D.equiv χ v : W) = j v := rfl

theorem pull_symm_apply (w : space τ (χ.comp q)) : j ((D.equiv χ).symm w) = (w : W) :=
  congrArg Subtype.val ((D.equiv χ).apply_symm_apply w)

theorem unique_equiv :
    ∃! e : space ρ χ ≃ₗ[K] space τ (χ.comp q), e.toLinearMap = D.pull χ := by
  refine ⟨D.equiv χ, rfl, fun e he => ?_⟩
  exact LinearEquiv.ext fun v => LinearMap.congr_fun he v

theorem equiv_restrict (σ : G ≃* G) (δ : H ≃* H) (F : V ≃ₗ[K] V) (E : W ≃ₗ[K] W)
    (hq : ∀ h, q (δ h) = σ (q h)) (hχ : ∀ g, χ (σ g) = χ g)
    (hF : ∀ g v, F (ρ g v) = ρ (σ g) (F v)) (hE : ∀ h w, E (τ h w) = τ (δ h) (E w))
    (hj : ∀ v, j (F v) = E (j v)) (v : space ρ χ) :
    D.equiv χ (restrict ρ χ σ F hχ hF v) =
      restrict τ (χ.comp q) δ E (fun h => (congrArg χ (hq h)).trans (hχ _)) hE (D.equiv χ v) :=
  Subtype.ext (hj v)

/-- Descent from the refined space also commutes with the induced automorphisms. -/
theorem symm_restrict (σ : G ≃* G) (δ : H ≃* H) (F : V ≃ₗ[K] V) (E : W ≃ₗ[K] W)
    (hq : ∀ h, q (δ h) = σ (q h)) (hχ : ∀ g, χ (σ g) = χ g)
    (hF : ∀ g v, F (ρ g v) = ρ (σ g) (F v)) (hE : ∀ h w, E (τ h w) = τ (δ h) (E w))
    (hj : ∀ v, j (F v) = E (j v)) (w : space τ (χ.comp q)) :
    (D.equiv χ).symm
        (restrict τ (χ.comp q) δ E (fun h => (congrArg χ (hq h)).trans (hχ _)) hE w) =
      restrict ρ χ σ F hχ hF ((D.equiv χ).symm w) := by
  rw [LinearEquiv.symm_apply_eq, D.equiv_restrict χ σ δ F E hq hχ hF hE hj,
    LinearEquiv.apply_symm_apply]

variable {L : Type u''} [Group L] {U : Type v''} [AddCommGroup U] [Module K U]
  {r : L →* H} {υ : Representation K L U} {k : W →ₗ[K] U}
  (D' : IsInvariantPullback r τ υ k)

include D D' in
/-- Kernel-invariant descent is preserved under composition. -/
theorem comp : IsInvariantPullback (q.comp r) ρ υ (k.comp j) where
  surjective := D.surjective.comp D'.surjective
  injective := D'.injective.comp D.injective
  equivariant a v := by
    change k (j (ρ (q (r a)) v)) = υ a (k (j v))
    rw [D.equivariant, D'.equivariant]
  range_eq := by
    ext u
    rw [Representation.mem_invariants]
    constructor
    · rintro ⟨v, rfl⟩ a
      have ha : q (r a) = 1 := a.property
      change υ a (k (j v)) = k (j v)
      rw [← D'.equivariant, ← D.equivariant, ha, map_one, Module.End.one_apply]
    · intro hu
      have hu' : ∀ a, q (r a) = 1 → υ a u = u := fun a ha => hu ⟨a, ha⟩
      have hu₁ : u ∈ LinearMap.range k := by
        apply (D'.mem_range_iff u).mpr
        intro a ha
        exact hu' a (by rw [ha, map_one])
      obtain ⟨w, rfl⟩ := hu₁
      have hw : w ∈ LinearMap.range j := by
        apply (D.mem_range_iff w).mpr
        intro h hh
        obtain ⟨a, rfl⟩ := D'.surjective h
        apply D'.injective
        rw [D'.equivariant]
        exact hu' a hh
      obtain ⟨v, rfl⟩ := hw
      exact ⟨v, rfl⟩

theorem equiv_comp : (D.comp D').equiv χ = (D.equiv χ).trans (D'.equiv (χ.comp q)) := by
  exact LinearEquiv.ext fun _ => rfl

theorem symm_comp :
    ((D.comp D').equiv χ).symm = (D'.equiv (χ.comp q)).symm.trans (D.equiv χ).symm := by
  rw [equiv_comp, LinearEquiv.trans_symm]

end IsInvariantPullback

/-- The comparison through either common refinement agrees if both comparisons
pull back compatibly to a further common refinement. -/
theorem compare_common_refinements {X Y Z : Type*}
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (a : V ≃ₗ[K] X) (b : W ≃ₗ[K] X) (c : V ≃ₗ[K] Y) (d : W ≃ₗ[K] Y)
    (l : X ≃ₗ[K] Z) (r : Y ≃ₗ[K] Z)
    (hV : a.trans l = c.trans r) (hW : b.trans l = d.trans r) :
    a.trans b.symm = c.trans d.symm := by
  apply LinearEquiv.ext
  intro x
  apply (b.trans l).injective
  calc
    _ = (a.trans l) x := by simp
    _ = (c.trans r) x := by rw [hV]
    _ = _ := by
      rw [hW]
      simp

theorem characterDescent : CharacterDescentStatement.{w,u,u',u'',v,v',v''} := by
  intro K _ G _ H _ V _ _ W _ _ q ρ τ j D χ
  refine ⟨D.unique_equiv χ, D.equiv_restrict χ, ?_⟩
  intro L _ U _ _ r υ k D'
  exact ⟨D.comp D', LinearMap.ext fun _ => rfl⟩

end Langlands.FiniteCharacter
