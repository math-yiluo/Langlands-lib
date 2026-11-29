import Langlands.BushnellKutzko.HeisenbergExtensionTransfer
import Langlands.BushnellKutzko.CharacterTwistOfExtensions

/-!
# Transporting an extension along an equivalence of coinduced representations
-/

noncomputable section

namespace Langlands.BushnellKutzko

open Representation Langlands.Clifford

universe uG uW₁ uW₂ uX

variable {G : Type uG} [Group G] {U Γ P Q J₁ K₁ J₂ K₂ B : Subgroup G}
  {W₁ : Type uW₁} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
  {W₂ : Type uW₂} [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
  {X : Type uX} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

omit [FiniteDimensional ℂ X] in
/-- **The restriction of an intertwined extension is the intertwined extension.** Let `κ₁` be a
representation of `K₁ ≥ Q` whose restriction to `J₁ ≤ Q` is equivalent to an irreducible `η₁`
with one-dimensional intertwining spaces, and let `ηQ` be an extension of `η₁` to `Q`, where `Q`
normalizes `J₁`. If every element of `B` intertwines both `κ₁` and `ηQ`, and every character of
`Q` trivial on `J₁` and invariant under conjugation by `B` where defined is trivial, then the
restriction of `κ₁` to `Q` is equivalent to `ηQ`. -/
theorem nonempty_equiv_of_intertwined_extensions (hJ₁Q : J₁ ≤ Q) (hQK₁ : Q ≤ K₁)
    (hJ₁K₁ : J₁ ≤ K₁) (hnormQ : ∀ q ∈ Q, ∀ j ∈ J₁, q * j * q⁻¹ ∈ J₁)
    (η₁ : Representation ℂ J₁ W₁) [η₁.IsIrreducible]
    (hone : ∀ y : G, Intertwines η₁ η₁ y → Module.finrank ℂ (intertwiningSpace η₁ η₁ y) = 1)
    (κ₁ : Representation ℂ K₁ X) (e : Representation.Equiv (κ₁.comp (Subgroup.inclusion hJ₁K₁)) η₁)
    (hκ₁ : ∀ y ∈ B, Intertwines κ₁ κ₁ y)
    (ηQ : Representation ℂ Q W₁) (hηQ : ηQ.comp (Subgroup.inclusion hJ₁Q) = η₁)
    (hηQB : ∀ y ∈ B, Intertwines ηQ ηQ y)
    (htriv : ∀ χ : Q →* ℂˣ, (∀ x : Q, (x : G) ∈ J₁ → χ x = 1) →
      (∀ y ∈ B, ∀ x : Q, ∀ hx : y * x * y⁻¹ ∈ Q, χ ⟨_, hx⟩ = χ x) → ∀ x, χ x = 1) :
    Nonempty (Representation.Equiv (κ₁.comp (Subgroup.inclusion hQK₁)) ηQ) := by
  classical
  let eL := e.toLinearEquiv
  have he (j : J₁) (x : X) : eL (κ₁ (Subgroup.inclusion hJ₁K₁ j) x) = η₁ j (eL x) :=
    IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap j x
  -- `κ₁` on `Q`, transported to the space of `η₁`
  let κQ : Representation ℂ Q W₁ :=
    { toFun := fun q => eL.toLinearMap ∘ₗ κ₁ (Subgroup.inclusion hQK₁ q) ∘ₗ eL.symm.toLinearMap
      map_one' := by
        apply LinearMap.ext
        intro w
        simp
      map_mul' := fun q q' => by
        apply LinearMap.ext
        intro w
        simp [map_mul] }
  have hκQ (q : Q) (w : W₁) : κQ q w = eL (κ₁ (Subgroup.inclusion hQK₁ q) (eL.symm w)) := rfl
  -- the two representations of `Q` agree on `J₁`
  let N : Subgroup Q := J₁.subgroupOf Q
  have : N.Normal := ⟨fun n hn q => hnormQ q q.2 n hn⟩
  have hηQJ (j : Q) (hj : (j : G) ∈ J₁) : ηQ j = η₁ ⟨j, hj⟩ := by
    have := congrArg (fun φ : J₁ →* Module.End ℂ W₁ => φ ⟨j, hj⟩) hηQ
    exact this
  have hN : ∀ n ∈ N, κQ n = ηQ n := by
    intro n hn
    apply LinearMap.ext
    intro w
    rw [hκQ, hηQJ n hn]
    have h1 := he ⟨n, hn⟩ (eL.symm w)
    rw [LinearEquiv.apply_symm_apply] at h1
    exact h1
  have hirr : Representation.IsIrreducible (ηQ.comp N.subtype) := by
    have heq : ηQ.comp N.subtype = η₁.comp (Subgroup.subgroupOfEquivOfLe hJ₁Q).toMonoidHom := by
      apply MonoidHom.ext
      intro n
      exact hηQJ n n.2
    rw [heq]
    exact isIrreducible_comp_of_surjective η₁ _ (Subgroup.subgroupOfEquivOfLe hJ₁Q).surjective
      inferInstance
  obtain ⟨χ, hχN, hχ⟩ := exists_character_twist N κQ ηQ hN hirr
  -- invariance of the character under conjugation by `B`
  have hinv : ∀ y ∈ B, ∀ x : Q, ∀ hx : y * x * y⁻¹ ∈ Q, χ ⟨_, hx⟩ = χ x := by
    intro y hy x hx
    obtain ⟨f, hf⟩ := hκ₁ y hy
    obtain ⟨g, hg⟩ := hηQB y hy
    -- both restrict to intertwiners of `η₁`
    let f₁ : intertwiningSpace η₁ η₁ y :=
      ⟨eL.toLinearMap ∘ₗ f.toLinearMap ∘ₗ eL.symm.toLinearMap, fun d => by
        apply LinearMap.ext
        intro w
        let d' : intertwiningDomain K₁ K₁ y := ⟨d, hJ₁K₁ d.2.1, hJ₁K₁ d.2.2⟩
        have h1 := IntertwiningMap.isIntertwining _ _ f d' (eL.symm w)
        have h2 := he (intertwiningDomainConj J₁ J₁ y d) (eL.symm w)
        have h3 := he (intertwiningDomainIncl J₁ J₁ y d) (f (eL.symm w))
        rw [LinearEquiv.apply_symm_apply] at h2
        change eL (f (eL.symm (η₁ (intertwiningDomainConj J₁ J₁ y d) w))) =
          η₁ (intertwiningDomainIncl J₁ J₁ y d) (eL (f (eL.symm w)))
        rw [← h2, LinearEquiv.symm_apply_apply, ← h3]
        exact congrArg eL h1⟩
    let g₁ : intertwiningSpace η₁ η₁ y :=
      ⟨g.toLinearMap, fun d => by
        apply LinearMap.ext
        intro w
        let d' : intertwiningDomain Q Q y := ⟨d, hJ₁Q d.2.1, hJ₁Q d.2.2⟩
        have h1 := IntertwiningMap.isIntertwining _ _ g d' w
        change g (ηQ (intertwiningDomainConj Q Q y d') w) =
          ηQ (intertwiningDomainIncl Q Q y d') (g w) at h1
        have e1 : ηQ (intertwiningDomainConj Q Q y d') = η₁ (intertwiningDomainConj J₁ J₁ y d) :=
          hηQJ _ (intertwiningDomainConj J₁ J₁ y d).2
        have e2 : ηQ (intertwiningDomainIncl Q Q y d') = η₁ (intertwiningDomainIncl J₁ J₁ y d) :=
          hηQJ _ (intertwiningDomainIncl J₁ J₁ y d).2
        rw [e1, e2] at h1
        exact h1⟩
    have hg₁ : g₁ ≠ 0 := fun h0 => hg (IntertwiningMap.ext (LinearMap.ext fun w =>
      LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap h0) w))
    have hf₁ : f₁ ≠ 0 := by
      intro h0
      apply hf
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro x'
      have h1 := LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap h0) (eL x')
      change eL (f (eL.symm (eL x'))) = 0 at h1
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.map_eq_zero_iff] at h1
      exact h1
    have hdim := hone y ⟨g₁, hg₁⟩
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' g₁ hg₁).mp hdim f₁
    -- compare the two intertwining relations at `x`
    let dx : intertwiningDomain K₁ K₁ y := ⟨Subgroup.inclusion hQK₁ x, hQK₁ hx, hQK₁ x.2⟩
    let dq : intertwiningDomain Q Q y := ⟨x, hx, x.2⟩
    obtain ⟨w, hw⟩ : ∃ w, g w ≠ 0 := by
      by_contra! h
      exact hg (IntertwiningMap.ext (LinearMap.ext h))
    have hfx := IntertwiningMap.isIntertwining _ _ f dx (eL.symm w)
    have hgx := IntertwiningMap.isIntertwining _ _ g dq w
    change g (ηQ ⟨_, hx⟩ w) = ηQ x (g w) at hgx
    have hfw (z : W₁) : eL (f (eL.symm z)) = c • g z := by
      have := LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap hc) z
      exact this.symm
    have hconj : (intertwiningDomainConj K₁ K₁ y dx : K₁) = Subgroup.inclusion hQK₁ ⟨_, hx⟩ := rfl
    have hincl : (intertwiningDomainIncl K₁ K₁ y dx : K₁) = Subgroup.inclusion hQK₁ x := rfl
    change f (κ₁ (intertwiningDomainConj K₁ K₁ y dx) (eL.symm w)) =
      κ₁ (intertwiningDomainIncl K₁ K₁ y dx) (f (eL.symm w)) at hfx
    rw [hconj, hincl] at hfx
    have hfx' := congrArg eL hfx
    -- rewrite through `κQ = χ ηQ`
    have hκ1 : eL (f (κ₁ (Subgroup.inclusion hQK₁ ⟨_, hx⟩) (eL.symm w))) =
        ((χ ⟨_, hx⟩ : ℂˣ) : ℂ) • (c • g (ηQ ⟨_, hx⟩ w)) := by
      have h1 : κ₁ (Subgroup.inclusion hQK₁ ⟨_, hx⟩) (eL.symm w) =
          eL.symm (κQ ⟨_, hx⟩ w) := by
        rw [hκQ, LinearEquiv.symm_apply_apply]
      rw [h1, hχ, LinearMap.smul_apply]
      simp only [map_smul]
      rw [hfw]
    have hκ2 : eL (κ₁ (Subgroup.inclusion hQK₁ x) (f (eL.symm w))) =
        ((χ x : ℂˣ) : ℂ) • ηQ x (c • g w) := by
      have h1 : κ₁ (Subgroup.inclusion hQK₁ x) (f (eL.symm w)) =
          eL.symm (κQ x (eL (f (eL.symm w)))) := by
        rw [hκQ, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      rw [h1, LinearEquiv.apply_symm_apply, hχ, LinearMap.smul_apply, hfw]
    rw [hκ1, hκ2, hgx, map_smul, smul_smul, smul_smul] at hfx'
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hf₁ (by rw [← hc, zero_smul])
    have hne : ηQ x (g w) ≠ 0 := by
      intro h0
      apply hw
      have := congrArg (ηQ x⁻¹) h0
      rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
        map_zero] at this
    have hfin := smul_left_injective ℂ hne hfx'
    exact Units.ext (mul_right_cancel₀ hc0 hfin)
  have htrivχ := htriv χ (fun x hx => hχN x hx) hinv
  refine ⟨Representation.Equiv.mk eL fun q => ?_⟩
  apply LinearMap.ext
  intro x'
  change eL (κ₁ (Subgroup.inclusion hQK₁ q) x') = ηQ q (eL x')
  have h1 := LinearMap.congr_fun (hχ q) (eL x')
  rw [htrivχ q, Units.val_one, one_smul, hκQ, LinearEquiv.symm_apply_apply] at h1
  exact h1

omit [FiniteDimensional ℂ W₁] in
/-- **Extracting the second extension.** Let `P, U ≤ Γ` with `Γ = P U` and `P ∩ U = Q`, let
`J₂ ≤ U` and `J₂ ≤ K₂ ≤ Γ`, and let `P` and `K₂` have finite index in `Γ`. Let `σ` be a
representation of `P` on a finite-dimensional space whose restriction to `Q` is equivalent to
`ηQ`, let `η₂` be a representation of `J₂` on a finite-dimensional space, and suppose that the
representations of `U` coinduced from `η₂` and from `ηQ` are equivalent. If the
self-intertwining of `η₂` in `Γ` lies in `K₂` and `dim σ · (Γ : P) = (Γ : K₂) · dim η₂`,
then `η₂` extends on its own space to a representation `κ₂` of `K₂` such that the
representations of `Γ` coinduced from `σ` and from `κ₂` are equivalent. -/
theorem exists_extension_of_coind_equiv (hQP : Q ≤ P) (hQU : Q ≤ U) (hPΓ : P ≤ Γ) (hUΓ : U ≤ Γ)
    (hK₂Γ : K₂ ≤ Γ) (hJ₂K₂ : J₂ ≤ K₂) (hJ₂U : J₂ ≤ U)
    (hPU : ∀ x ∈ P, x ∈ U → x ∈ Q) (hΓ : ∀ γ ∈ Γ, ∃ p ∈ P, ∃ u ∈ U, γ = p * u)
    [(K₂.subgroupOf Γ).FiniteIndex] [(P.subgroupOf Γ).FiniteIndex]
    (σ : Representation ℂ P X) (η₂ : Representation ℂ J₂ W₂) (ηQ : Representation ℂ Q W₁)
    (eQ : Representation.Equiv (σ.comp (Subgroup.inclusion hQP)) ηQ)
    (E : (coindOfLe hJ₂U η₂).Equiv (coindOfLe hQU ηQ))
    (hI₂ : ∀ x : Γ, Intertwines η₂ η₂ (x : G) → (x : G) ∈ K₂)
    (hdeg : Module.finrank ℂ X * (P.subgroupOf Γ).index =
      (K₂.subgroupOf Γ).index * Module.finrank ℂ W₂) :
    ∃ κ₂ : Representation ℂ K₂ W₂, κ₂.comp (Subgroup.inclusion hJ₂K₂) = η₂ ∧
      Nonempty ((coindOfLe hPΓ σ).Equiv (coindOfLe hK₂Γ κ₂)) := by
  classical
  let R₁ := coindRestrictEquiv hPΓ hUΓ hQP hQU hPU hΓ σ
  let eQ' : Representation.Equiv (subgroupOfRep hQU (σ.comp (Subgroup.inclusion hQP)))
      (subgroupOfRep hQU ηQ) :=
    Representation.Equiv.mk eQ.toLinearEquiv fun q =>
      eQ.toIntertwiningMap.isIntertwining' (Subgroup.subgroupOfEquivOfLe hQU q)
  let R₂ := coindEquivOfEquiv _ eQ'
  let R := R₁.trans (R₂.trans E.symm)
  obtain ⟨i, p, hpi⟩ := exists_split_of_equiv_coindOfLe hJ₂U hUΓ R
  have hHA : J₂.subgroupOf Γ ≤ K₂.subgroupOf Γ := fun x hx => hJ₂K₂ hx
  have : FiniteDimensional ℂ (coindV (P.subgroupOf Γ).subtype (subgroupOfRep hPΓ σ)) :=
    finiteDimensional_coindV _ _
  have hsupp : ∀ x : Γ, Intertwines (subgroupOfRep (hJ₂U.trans hUΓ) η₂)
      (subgroupOfRep (hJ₂U.trans hUΓ) η₂) x → x ∈ K₂.subgroupOf Γ :=
    fun x hx => hI₂ x (intertwines_of_intertwines_subgroupOfRep _ hx)
  have hdim : Module.finrank ℂ (coindV (P.subgroupOf Γ).subtype (subgroupOfRep hPΓ σ)) =
      (K₂.subgroupOf Γ).index * Module.finrank ℂ W₂ := by
    rw [finrank_coindV, mul_comm, hdeg]
  obtain ⟨κ, hκ, ⟨E₂⟩, -⟩ := extensionFromInducedDegree Γ (J₂.subgroupOf Γ) (K₂.subgroupOf Γ)
    hHA W₂ _ (subgroupOfRep (hJ₂U.trans hUΓ) η₂) (coindOfLe hPΓ σ) i p hpi hsupp hdim
  let κ₂ : Representation ℂ K₂ W₂ := κ.comp (Subgroup.subgroupOfEquivOfLe hK₂Γ).symm.toMonoidHom
  have hext : κ₂.comp (Subgroup.inclusion hJ₂K₂) = η₂ := by
    apply MonoidHom.ext
    intro j
    have h1 := congrArg (fun φ : J₂.subgroupOf Γ →* Module.End ℂ W₂ =>
      φ ⟨⟨j, hJ₂U.trans hUΓ j.2⟩, j.2⟩) hκ
    exact h1
  have hsub : subgroupOfRep hK₂Γ κ₂ = κ := by
    apply MonoidHom.ext
    intro a
    simp [κ₂, subgroupOfRep]
  refine ⟨κ₂, hext, ?_⟩
  unfold coindOfLe
  rw [hsub]
  exact ⟨E₂⟩

end Langlands.BushnellKutzko
