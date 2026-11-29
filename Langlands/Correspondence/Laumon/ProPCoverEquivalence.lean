import Langlands.Correspondence.Laumon.MaximalProPQuotientMap

/-!
# Covers with `p`-group monodromy and maximal pro-`p` quotients

Let `f : X ⟶ Y` be a morphism of connected schemes, `x` a geometric point of `X` and
`ψ = pullbackPathHom f x : π₁(X, x) → π₁(Y, f ∘ x)`. The action of `π₁(X, x)` on the fibre of a
pulled back cover `f^* E` is the action of `π₁(Y, f ∘ x)` on the fibre of `E` through `ψ`, so
pullback preserves `p`-group monodromy. The fibre of a cover with `p`-group monodromy is acted
on through the maximal pro-`p` quotient. Hence, if `ψ` induces a surjection of maximal pro-`p`
quotients, pullback along `f` is fully faithful on covers with `p`-group monodromy, and if it
induces a bijection, every cover of `X` with `p`-group monodromy is the pullback of a cover of
`Y` with `p`-group monodromy (Katz 1986, proof of Proposition (1.4.2), p. 79).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry PreGaloisCategory Scheme.FiniteEtale

open scoped FintypeCatDiscrete

namespace Langlands.Henniart.Laumon

section PGroup

variable (p : ℕ) {G : Type*} [Group G] {S : Type*} [MulAction G S]

/-- The image of `G` in the permutations of `S` is a `p`-group if and only if every `g : G` has
a power `g ^ p ^ k` acting trivially on `S`. -/
theorem isPGroup_range_toPermHom_iff :
    IsPGroup p (MulAction.toPermHom G S).range ↔ ∀ g : G, ∃ k : ℕ, ∀ s : S, g ^ p ^ k • s = s := by
  constructor
  · intro h g
    obtain ⟨k, hk⟩ := h ⟨MulAction.toPermHom G S g, g, rfl⟩
    have hk' : MulAction.toPermHom G S (g ^ p ^ k) = 1 := by
      rw [map_pow]
      exact congrArg Subtype.val hk
    exact ⟨k, fun s => congrArg (fun π : Equiv.Perm S => π s) hk'⟩
  · rintro h ⟨_, g, rfl⟩
    obtain ⟨k, hk⟩ := h g
    refine ⟨k, Subtype.ext ?_⟩
    change (MulAction.toPermHom G S g) ^ p ^ k = 1
    rw [← map_pow]
    exact Equiv.ext hk

end PGroup

section Monodromy

variable {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (p : ℕ)

/-- Two elements of `π₁(Y, t)` with the same image in the maximal pro-`p` quotient act in the
same way on the fibre of a cover with `p`-group monodromy. -/
theorem smul_eq_of_mk_eq {t : Spec (.of Ω) ⟶ Y} {E : Y.FiniteEtale}
    (hE : HasPGroupMonodromy p t E) {b b' : Aut (fiber t)}
    (h : (QuotientGroup.mk b : maximalProPQuotient p (Aut (fiber t))) = QuotientGroup.mk b')
    (w : (fiber t).obj E) : b • w = b' • w := by
  have hn : b⁻¹ * b' ∈ maximalProPKernel p (Aut (fiber t)) := QuotientGroup.eq.mp h
  calc b • w = b • ((b⁻¹ * b') • w) := by rw [smul_eq_of_mem_maximalProPKernel p hE hn]
    _ = b' • w := by rw [← mul_smul, mul_inv_cancel_left]

end Monodromy

section Pullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ X)

/-- `pullbackFiberIso f x` at `P`, followed by its inverse, is the identity, elementwise. -/
theorem pullbackFiberIso_inv_app_hom_app (P : Y.FiniteEtale)
    (z : (fiber x).obj ((pullback f).obj P)) :
    (pullbackFiberIso f x).inv.app P ((pullbackFiberIso f x).hom.app P z) = z :=
  ConcreteCategory.congr_hom ((pullbackFiberIso f x).hom_inv_id_app P) z

/-- The inverse of `pullbackFiberIso f x` at `P`, followed by it, is the identity,
elementwise. -/
theorem pullbackFiberIso_hom_app_inv_app (P : Y.FiniteEtale) (w : (fiber (x ≫ f)).obj P) :
    (pullbackFiberIso f x).hom.app P ((pullbackFiberIso f x).inv.app P w) = w :=
  ConcreteCategory.congr_hom ((pullbackFiberIso f x).inv_hom_id_app P) w

/-- `pullbackFiberIso f x` is injective at each `P`. -/
theorem pullbackFiberIso_hom_app_injective (P : Y.FiniteEtale) :
    Function.Injective ((pullbackFiberIso f x).hom.app P) := fun a b h => by
  rw [← pullbackFiberIso_inv_app_hom_app f x P a, h, pullbackFiberIso_inv_app_hom_app]

/-- The identification `pullbackFiberIso f x` of the fibre of `f^* P` at `x` with the fibre of
`P` at `f ∘ x` intertwines the action of `σ ∈ π₁(X, x)` with that of `pullbackPathHom f x σ`. -/
theorem pullbackPathHom_smul (σ : Aut (fiber x)) (P : Y.FiniteEtale)
    (z : (fiber x).obj ((pullback f).obj P)) :
    pullbackPathHom f x σ • (pullbackFiberIso f x).hom.app P z =
      (pullbackFiberIso f x).hom.app P (σ • z) := by
  have h : pullbackPathHom f x σ • (pullbackFiberIso f x).hom.app P z =
      (pullbackFiberIso f x).hom.app P (σ.asIso.hom.app _ ((pullbackFiberIso f x).inv.app P
        ((pullbackFiberIso f x).hom.app P z))) := rfl
  rw [h, pullbackFiberIso_inv_app_hom_app, mulAction_def]

/-- Pullback along `f` preserves `p`-group monodromy: if the image of `π₁(Y, f ∘ x)` in the
permutations of the fibre of `E` is a `p`-group, so is the image of `π₁(X, x)` in the
permutations of the fibre of `f^* E`. -/
theorem hasPGroupMonodromy_pullback (p : ℕ) {E : Y.FiniteEtale}
    (hE : HasPGroupMonodromy p (x ≫ f) E) : HasPGroupMonodromy p x ((pullback f).obj E) := by
  rw [HasPGroupMonodromy, isPGroup_range_toPermHom_iff] at hE ⊢
  intro σ
  obtain ⟨k, hk⟩ := hE (pullbackPathHom f x σ)
  refine ⟨k, fun z => pullbackFiberIso_hom_app_injective f x E ?_⟩
  rw [← pullbackPathHom_smul, map_pow, hk]

/-- Naturality of `pullbackFiberIso f x`, elementwise. -/
theorem fiber_map_pullbackFiberIso_hom_app {E E' : Y.FiniteEtale} (φ : E ⟶ E')
    (z : (fiber x).obj ((pullback f).obj E)) :
    (fiber (x ≫ f)).map φ ((pullbackFiberIso f x).hom.app E z) =
      (pullbackFiberIso f x).hom.app E' ((fiber x).map ((pullback f).map φ) z) :=
  (ConcreteCategory.congr_hom ((pullbackFiberIso f x).hom.naturality φ) z).symm

variable [ConnectedSpace X] [ConnectedSpace Y] (p : ℕ)

/-- **Full faithfulness.** If `pullbackPathHom f x` induces a surjection of maximal pro-`p`
quotients, pullback along `f` is bijective on morphisms between covers of `Y` with `p`-group
monodromy at `f ∘ x`. -/
theorem bijective_pullback_map
    (hΦ : Function.Surjective
      (maximalProPQuotientMap p (pullbackPathHom f x) (continuous_pullbackPathHom f x)))
    {E E' : Y.FiniteEtale} (hE : HasPGroupMonodromy p (x ≫ f) E)
    (hE' : HasPGroupMonodromy p (x ≫ f) E') :
    Function.Bijective fun φ : E ⟶ E' => (pullback f).map φ := by
  refine ⟨fun φ₁ φ₂ h => (fiber (x ≫ f)).map_injective ?_, fun g => ?_⟩
  · have h' : (pullback f).map φ₁ = (pullback f).map φ₂ := h
    refine FintypeCat.hom_ext _ _ fun w => ?_
    rw [← pullbackFiberIso_hom_app_inv_app f x E w, fiber_map_pullbackFiberIso_hom_app,
      fiber_map_pullbackFiberIso_hom_app, h']
  · let τ := pullbackFiberIso f x
    let h : (fiber (x ≫ f)).obj E ⟶ (fiber (x ≫ f)).obj E' :=
      τ.inv.app E ≫ (fiber x).map g ≫ τ.hom.app E'
    have hh : ∀ z, h (τ.hom.app E z) = τ.hom.app E' ((fiber x).map g z) := fun z => by
      change τ.hom.app E' ((fiber x).map g (τ.inv.app E (τ.hom.app E z))) = _
      rw [pullbackFiberIso_inv_app_hom_app]
    have hequiv : ∀ (b : Aut (fiber (x ≫ f))) (w : (fiber (x ≫ f)).obj E), h (b • w) = b • h w := by
      intro b w
      obtain ⟨a, ha⟩ := hΦ (QuotientGroup.mk b)
      obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective a
      have hσ : (QuotientGroup.mk (pullbackPathHom f x σ) :
          maximalProPQuotient p (Aut (fiber (x ≫ f)))) = QuotientGroup.mk b := ha
      rw [← smul_eq_of_mk_eq p hE hσ, ← smul_eq_of_mk_eq p hE' hσ,
        ← pullbackFiberIso_hom_app_inv_app f x E w, pullbackPathHom_smul, hh, hh,
        ← mulAction_naturality, pullbackPathHom_smul]
    let hA : (functorToAction (fiber (x ≫ f))).obj E ⟶ (functorToAction (fiber (x ≫ f))).obj E' :=
      { hom := h
        comm := fun b => FintypeCat.hom_ext _ _ fun w => hequiv b w }
    let φ := (functorToAction (fiber (x ≫ f))).preimage hA
    have hφ : (fiber (x ≫ f)).map φ = h := by
      rw [← functorToAction_map, Functor.map_preimage]
    refine ⟨φ, (fiber x).map_injective (FintypeCat.hom_ext _ _ fun z => ?_)⟩
    apply pullbackFiberIso_hom_app_injective f x E'
    change τ.hom.app E' ((fiber x).map ((pullback f).map φ) z) = τ.hom.app E' ((fiber x).map g z)
    rw [← fiber_map_pullbackFiberIso_hom_app, hφ, hh]

/-- **Essential surjectivity.** If `pullbackPathHom f x` induces a bijection of maximal pro-`p`
quotients, every finite étale cover of `X` with `p`-group monodromy at `x` is isomorphic to the
pullback of a finite étale cover of `Y` with `p`-group monodromy at `f ∘ x`. -/
theorem exists_pullback_iso
    (hΦ : Function.Bijective
      (maximalProPQuotientMap p (pullbackPathHom f x) (continuous_pullbackPathHom f x)))
    {D : X.FiniteEtale} (hD : HasPGroupMonodromy p x D) :
    ∃ E : Y.FiniteEtale, HasPGroupMonodromy p (x ≫ f) E ∧
      Nonempty ((pullback f).obj E ≅ D) := by
  let A := Aut (fiber x)
  let B := Aut (fiber (x ≫ f))
  let Φ := maximalProPQuotientContinuousMap p (pullbackPathHom f x)
    (continuous_pullbackPathHom f x)
  have : IsClosed (maximalProPKernel p B : Set B) := isClosed_maximalProPKernel (p := p)
  let e : maximalProPQuotient p A ≃ₜ maximalProPQuotient p B :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hΦ) Φ.continuous
  let Φe : maximalProPQuotient p A ≃ₜ* maximalProPQuotient p B :=
    { toMulEquiv := MulEquiv.ofBijective Φ hΦ
      continuous_toFun := Φ.continuous
      continuous_invFun := e.symm.continuous }
  have hΦe : ∀ σ : A, Φe.symm (QuotientGroup.mk (pullbackPathHom f x σ)) = QuotientGroup.mk σ :=
    fun σ => Φe.symm_apply_apply (QuotientGroup.mk σ)
  -- the action of the maximal pro-`p` quotient of `π₁(X, x)` on the fibre of `D`
  let S := (fiber x).obj D
  let ρA : maximalProPQuotient p A →* Equiv.Perm S :=
    QuotientGroup.lift _ (MulAction.toPermHom A S) (maximalProPKernel_le_ker_toPermHom p hD)
  let _ : MulAction (maximalProPQuotient p A) S := MulAction.compHom S ρA
  have hmk : ∀ (σ : A) (s : S), (QuotientGroup.mk σ : maximalProPQuotient p A) • s = σ • s :=
    fun _ _ => rfl
  have hcont : ContinuousSMul (maximalProPQuotient p A) S := by
    refine ⟨?_⟩
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
    exact continuous_smul (M := A) (X := S)
  let S' : ContAction FintypeCat (maximalProPQuotient p A) :=
    ⟨Action.FintypeCat.ofMulAction (maximalProPQuotient p A) S, hcont⟩
  let T : ContAction FintypeCat B :=
    (ContAction.res FintypeCat
      ((Φe.symm : maximalProPQuotient p B →ₜ* maximalProPQuotient p A).comp
        (maximalProPQuotientMk p))).obj S'
  let E := (functorToContAction (fiber (x ≫ f))).objPreimage T
  let i := (functorToContAction (fiber (x ≫ f))).objObjPreimageIso T
  let j := (ObjectProperty.ι _).mapIso i
  let k : (fiber (x ≫ f)).obj E ≅ S := (Action.forget _ B).mapIso j
  have hk : ∀ (b : B) (w : (fiber (x ≫ f)).obj E),
      k.hom (b • w) = Φe.symm (QuotientGroup.mk b) • k.hom w :=
    fun b w => ConcreteCategory.congr_hom (j.hom.comm b) w
  have hkinj : Function.Injective k.hom := fun a b h => by
    rw [← FintypeCat.hom_inv_id_apply k a, h, FintypeCat.hom_inv_id_apply]
  refine ⟨E, ?_, ?_⟩
  · rw [HasPGroupMonodromy, isPGroup_range_toPermHom_iff] at hD ⊢
    intro b
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (Φe.symm (QuotientGroup.mk b))
    obtain ⟨n, hn⟩ := hD σ
    refine ⟨n, fun w => hkinj ?_⟩
    rw [hk, QuotientGroup.mk_pow, map_pow, ← hσ, ← QuotientGroup.mk_pow, hmk, hn]
  · let τ := pullbackFiberIso f x
    let κ : (fiber x).obj ((pullback f).obj E) ≅ S := τ.app E ≪≫ k
    have hκ : ∀ z, κ.hom z = k.hom (τ.hom.app E z) := fun _ => rfl
    refine ⟨(functorToAction (fiber x)).preimageIso (Action.mkIso κ fun σ =>
      FintypeCat.hom_ext _ _ fun z => ?_)⟩
    revert z
    change ∀ z : (fiber x).obj ((pullback f).obj E), κ.hom (σ • z) = σ • κ.hom z
    intro z
    rw [hκ, hκ, ← pullbackPathHom_smul, hk, hΦe, hmk]

end Pullback

end Langlands.Henniart.Laumon
