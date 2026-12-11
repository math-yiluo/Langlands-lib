import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthReductionProof
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-!
# Sums over the composition factors of `(𝔤_ℂ, K)`-modules

Let `τ` be a function on `(𝔤_ℂ, K)`-modules with values in an additive group, constant on
equivalence classes. For a composition series `s` of the lattice of jointly stable subspaces of a
module `X`, `factorSum τ X s` is the sum of `τ` over the subquotients `s i.succ / s i.castSucc`.
By the Jordan–Hölder theorem (`CompositionSeries.jordan_holder`) this sum does not depend on the
series (`factorSum_eq`). It is additive along short exact sequences and constant on equivalence
classes. Hence it defines an additive map on the Grothendieck group of finite-length
Harish-Chandra modules (`exists_addMonoidHom_factorSum`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.VirtualRepresentation

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w' w''

section Order

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- Let `f`, `g` be monotone with `g ∘ f = id`. If every `c` strictly between `f a` and `f b`
satisfies `f (g c) = c`, then `a ⋖ b` implies `f a ⋖ f b`. -/
theorem covBy_map_of_leftInverse (f : α → β) (g : β → α) (hf : Monotone f) (hg : Monotone g)
    (hgf : ∀ a, g (f a) = a) {a b : α} (hab : a ⋖ b)
    (hfg : ∀ c, f a < c → c < f b → f (g c) = c) : f a ⋖ f b := by
  refine ⟨lt_of_le_of_ne (hf hab.1.le) fun h => hab.1.ne ?_, fun c hac hcb => ?_⟩
  · rw [← hgf a, h, hgf]
  · have h1 : a ≤ g c := (hgf a).symm.le.trans (hg hac.le)
    have h2 : g c ≤ b := (hg hcb.le).trans (hgf b).le
    refine hab.2 (lt_of_le_of_ne h1 fun h => hac.ne ?_) (lt_of_le_of_ne h2 fun h => hcb.ne ?_)
    · rw [← hfg c hac hcb, ← h]
    · rw [← hfg c hac hcb, h]

/-- Let `f`, `g` be monotone with `g ∘ f = id`. Then `f a ⋖ f b` implies `a ⋖ b`. -/
theorem covBy_of_map_covBy (f : α → β) (g : β → α) (hf : Monotone f) (hg : Monotone g)
    (hgf : ∀ a, g (f a) = a) {a b : α} (hab : f a ⋖ f b) : a ⋖ b := by
  have hinj : ∀ x y, f x = f y → x = y := fun x y h => by rw [← hgf x, h, hgf]
  refine ⟨lt_of_le_of_ne ((hgf a).symm.le.trans ((hg hab.1.le).trans (hgf b).le))
    fun h => hab.1.ne (congrArg f h), fun c hac hcb => hab.2
      (lt_of_le_of_ne (hf hac.le) fun h => hac.ne (hinj _ _ h))
      (lt_of_le_of_ne (hf hcb.le) fun h => hcb.ne (hinj _ _ h))⟩

end Order

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace GKModule

/-! ### Equivalence -/

theorem isEquivalent_refl (X : GKModule.{u, v, w} R) : X.IsEquivalent X :=
  ⟨LinearEquiv.refl ℂ X.Space, fun _ _ => rfl, fun _ _ => rfl⟩

theorem IsEquivalent.symm {X : GKModule.{u, v, w} R} {Y : GKModule.{u, v, w'} R}
    (h : X.IsEquivalent Y) : Y.IsEquivalent X := by
  obtain ⟨e, hK, hL⟩ := h
  have hK' : ∀ k x, e (X.compactAction k x) = Y.compactAction k (e x) := hK
  have hL' : ∀ Z x, e (X.lieAction Z x) = Y.lieAction Z (e x) := hL
  refine ⟨e.symm, fun k y => e.injective ?_, fun Z y => e.injective ?_⟩
  · change e (e.symm (Y.compactAction k y)) = e (X.compactAction k (e.symm y))
    rw [hK', LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · change e (e.symm (Y.lieAction Z y)) = e (X.lieAction Z (e.symm y))
    rw [hL', LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem IsEquivalent.trans {X : GKModule.{u, v, w} R} {Y : GKModule.{u, v, w'} R}
    {Z : GKModule.{u, v, w''} R} (h₁ : X.IsEquivalent Y) (h₂ : Y.IsEquivalent Z) :
    X.IsEquivalent Z := by
  obtain ⟨e₁, hK₁, hL₁⟩ := h₁
  obtain ⟨e₂, hK₂, hL₂⟩ := h₂
  refine ⟨e₁.trans e₂, fun k x => ?_, fun W x => ?_⟩
  · change e₂ (e₁ (X.compactAction k x)) = Z.compactAction k (e₂ (e₁ x))
    exact (congrArg e₂ (hK₁ k x)).trans (hK₂ k (e₁ x))
  · change e₂ (e₁ (X.lieAction W x)) = Z.lieAction W (e₂ (e₁ x))
    exact (congrArg e₂ (hL₁ W x)).trans (hL₂ W (e₁ x))

/-- A surjective intertwiner `F : M → N` with kernel `S` identifies `M / S` with `N`. -/
theorem isEquivalent_quotientOf {M : GKModule.{u, v, w} R} {N : GKModule.{u, v, w'} R}
    (S : Submodule ℂ M.Space) (hS : IsGKSubmodule M.compactAction M.lieAction S)
    (F : M.Space →ₗ[ℂ] N.Space) (hF : M.IsIntertwiner N F) (hsurj : Function.Surjective F)
    (hker : LinearMap.ker F = S) : (M.quotientOf S hS).IsEquivalent N := by
  let e : (M.Space ⧸ S) ≃ₗ[ℂ] N.Space :=
    (Submodule.quotEquivOfEq S (LinearMap.ker F) hker.symm).trans
      (F.quotKerEquivOfSurjective hsurj)
  have he : ∀ x : M.Space, e (S.mkQ x) = F x := fun x => rfl
  refine ⟨e, fun k y => ?_, fun Z y => ?_⟩
  · obtain ⟨x, rfl⟩ := S.mkQ_surjective y
    change e (S.mkQ (M.compactAction k x)) = N.compactAction k (e (S.mkQ x))
    rw [he, he]
    exact hF.1 k x
  · obtain ⟨x, rfl⟩ := S.mkQ_surjective y
    change e (S.mkQ (M.lieAction Z x)) = N.lieAction Z (e (S.mkQ x))
    rw [he, he]
    exact hF.2 Z x

/-! ### Subquotients -/

/-- The lattice of jointly stable subspaces of `X`. -/
abbrev StableLattice (X : GKModule.{u, v, w} R) : Type w :=
  GKStableSubspaces X.compactAction X.lieAction

theorem isGKSubmodule_comap (X : GKModule.{u, v, w} R) (a b : X.StableLattice) :
    IsGKSubmodule (X.ofStable b).compactAction (X.ofStable b).lieAction
      (a.val.comap b.val.subtype) :=
  ⟨fun k (x : b.val) hx => a.prop.1 k x.1 hx, fun Z (x : b.val) hx => a.prop.2 Z x.1 hx⟩

/-- The subquotient `b / (a ⊓ b)` of `X`. -/
def subquotient (X : GKModule.{u, v, w} R) (a b : X.StableLattice) : GKModule.{u, v, w} R :=
  (X.ofStable b).quotientOf (a.val.comap b.val.subtype) (X.isGKSubmodule_comap a b)

/-- An intertwiner `F : M → N` with `F b ⊆ d` induces an equivalence `b / (a ⊓ b) ≅ d / (c ⊓ d)`
when `d ⊆ F b + c` and, for `x ∈ b`, `F x ∈ c` exactly when `x ∈ a`. -/
theorem isEquivalent_subquotient {M : GKModule.{u, v, w} R} {N : GKModule.{u, v, w'} R}
    (F : M.Space →ₗ[ℂ] N.Space) (hF : M.IsIntertwiner N F) (a b : M.StableLattice)
    (c d : N.StableLattice) (hbd : ∀ x ∈ b.val, F x ∈ d.val)
    (hsurj : ∀ y ∈ d.val, ∃ x ∈ b.val, y - F x ∈ c.val)
    (hker : ∀ x ∈ b.val, F x ∈ c.val ↔ x ∈ a.val) :
    (M.subquotient a b).IsEquivalent (N.subquotient c d) := by
  let P := c.val.comap d.val.subtype
  let F₀ : b.val →ₗ[ℂ] d.val := (F.comp b.val.subtype).codRestrict d.val fun x => hbd x x.2
  have hF₀ : ∀ x : b.val, ((F₀ x : d.val) : N.Space) = F x := fun x => rfl
  let F₁ : b.val →ₗ[ℂ] (d.val ⧸ P) := P.mkQ.comp F₀
  refine isEquivalent_quotientOf _ _ F₁ ⟨fun k (x : b.val) => ?_, fun Z (x : b.val) => ?_⟩
    (fun y => ?_) ?_
  · show P.mkQ (F₀ ((M.ofStable b).compactAction k x)) =
      P.mkQ ((N.ofStable d).compactAction k (F₀ x))
    congr 1
    exact Subtype.ext (hF.1 k x.1)
  · show P.mkQ (F₀ ((M.ofStable b).lieAction Z x)) = P.mkQ ((N.ofStable d).lieAction Z (F₀ x))
    congr 1
    exact Subtype.ext (hF.2 Z x.1)
  · obtain ⟨y, rfl⟩ := P.mkQ_surjective y
    obtain ⟨x, hx, hxy⟩ := hsurj y y.2
    refine ⟨⟨x, hx⟩, ?_⟩
    change P.mkQ (F₀ ⟨x, hx⟩) = P.mkQ y
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change F x - (y : N.Space) ∈ c.val
    rw [← neg_sub]
    exact c.val.neg_mem hxy
  · ext (x : b.val)
    change P.mkQ (F₀ x) = 0 ↔ x.1 ∈ a.val
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hker x.1 x.2

/-! ### Transport of stable subspaces -/

section Transport

variable {M : GKModule.{u, v, w} R} {N : GKModule.{u, v, w'} R}
  (F : M.Space →ₗ[ℂ] N.Space) (hF : M.IsIntertwiner N F)

/-- The image of a jointly stable subspace under an intertwiner. -/
def stableMap (a : M.StableLattice) : N.StableLattice :=
  ⟨a.val.map F, by
    refine ⟨?_, ?_⟩
    · rintro k _ ⟨x, hx, rfl⟩
      exact ⟨_, a.prop.1 k x hx, hF.1 k x⟩
    · rintro Z _ ⟨x, hx, rfl⟩
      exact ⟨_, a.prop.2 Z x hx, hF.2 Z x⟩⟩

/-- The preimage of a jointly stable subspace under an intertwiner. -/
def stableComap (b : N.StableLattice) : M.StableLattice :=
  ⟨b.val.comap F, fun k x hx => by
      change F (M.compactAction k x) ∈ b.val
      rw [hF.1 k x]
      exact b.prop.1 k _ hx,
    fun Z x hx => by
      change F (M.lieAction Z x) ∈ b.val
      rw [hF.2 Z x]
      exact b.prop.2 Z _ hx⟩

theorem stableMap_val (a : M.StableLattice) : (stableMap F hF a).val = a.val.map F := rfl

theorem stableComap_val (b : N.StableLattice) : (stableComap F hF b).val = b.val.comap F := rfl

theorem stableMap_mono : Monotone (stableMap F hF) := fun _ _ h => Submodule.map_mono h

theorem stableComap_mono : Monotone (stableComap F hF) := fun _ _ h => Submodule.comap_mono h

theorem stableComap_stableMap (hinj : Function.Injective F) (a : M.StableLattice) :
    stableComap F hF (stableMap F hF a) = a :=
  Subtype.ext (Submodule.comap_map_eq_of_injective hinj a.val)

theorem stableMap_stableComap (b : N.StableLattice) (hb : b.val ≤ LinearMap.range F) :
    stableMap F hF (stableComap F hF b) = b :=
  Subtype.ext (Submodule.map_comap_eq_self hb)

theorem stableMap_stableComap_of_surjective (hsurj : Function.Surjective F)
    (b : N.StableLattice) : stableMap F hF (stableComap F hF b) = b :=
  Subtype.ext (Submodule.map_comap_eq_of_surjective hsurj b.val)

theorem stableComap_stableMap_of_le (a : M.StableLattice) (ha : LinearMap.ker F ≤ a.val) :
    stableComap F hF (stableMap F hF a) = a :=
  Subtype.ext (by
    change (a.val.map F).comap F = a.val
    rw [Submodule.comap_map_eq, sup_eq_left.mpr ha])

end Transport

/-! ### Sums over composition factors -/

section FactorSum

variable {A : Type*} [AddCommGroup A]

theorem covBy_step {X : GKModule.{u, v, w} R} (s : CompositionSeries X.StableLattice)
    (i : Fin s.length) : s (Fin.castSucc i) ⋖ s i.succ :=
  s.step i

/-- The sum of `τ` over the subquotients `s i.succ / s i.castSucc` of a composition series. -/
def factorSum (τ : GKModule.{u, v, w} R → A) (X : GKModule.{u, v, w} R)
    (s : CompositionSeries X.StableLattice) : A :=
  ∑ i : Fin s.length, τ (X.subquotient (s (Fin.castSucc i)) (s i.succ))

variable (τ : GKModule.{u, v, w} R → A)
  (hτ : ∀ Y Y' : GKModule.{u, v, w} R, Y.IsEquivalent Y' → τ Y = τ Y')
include hτ

omit [AddCommGroup A] in
/-- `τ` takes the same value on the subquotients of two intervals related by
`JordanHolderLattice.Iso` (second isomorphism theorem). -/
theorem eq_of_iso (X : GKModule.{u, v, w} R) {x y : X.StableLattice × X.StableLattice}
    (h : JordanHolderLattice.Iso x y) :
    τ (X.subquotient x.1 x.2) = τ (X.subquotient y.1 y.2) := by
  refine JordanHolderLattice.Iso.rel
    (fun x y => τ (X.subquotient x.1 x.2) = τ (X.subquotient y.1 y.2))
    rfl (fun h => h.symm) (fun h₁ h₂ => h₁.trans h₂) (fun {a b} _ => ?_) h
  refine hτ _ _ (IsEquivalent.symm ?_)
  refine isEquivalent_subquotient LinearMap.id ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (a ⊓ b) b a
    (a ⊔ b) (fun x hx => Submodule.mem_sup_right hx) (fun y hy => ?_)
    (fun x hx => ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩)
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hy
  refine ⟨q, hq, ?_⟩
  simpa only [LinearMap.id_apply, add_sub_cancel_right] using hp

/-- **Jordan–Hölder**: two composition series with the same ends have the same factor sum. -/
theorem factorSum_eq (X : GKModule.{u, v, w} R) (s t : CompositionSeries X.StableLattice)
    (hh : s.head = t.head) (hl : s.last = t.last) : factorSum τ X s = factorSum τ X t := by
  obtain ⟨e, he⟩ := CompositionSeries.jordan_holder s t hh hl
  exact Fintype.sum_equiv e _ _ fun i => eq_of_iso τ hτ X (he i)

omit hτ in
/-- The factor sum of two composed series is the sum of their factor sums. -/
theorem factorSum_smash (X : GKModule.{u, v, w} R) (p q : CompositionSeries X.StableLattice)
    (h : p.last = q.head) :
    factorSum τ X (p.smash q h) = factorSum τ X p + factorSum τ X q := by
  change ∑ i : Fin (p.length + q.length), _ = _
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg₂ (fun a b => τ (X.subquotient a b)) (RelSeries.smash_castAdd h i)
      (RelSeries.smash_succ_castAdd h i)
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg₂ (fun a b => τ (X.subquotient a b)) (RelSeries.smash_natAdd h i)
      (RelSeries.smash_succ_natAdd h i)

section Series

variable {M N : GKModule.{u, v, w} R} (F : M.Space →ₗ[ℂ] N.Space) (hF : M.IsIntertwiner N F)
include hF

omit hτ in
/-- A composition series pushed forward along an injective intertwiner. -/
def seriesMap (hinj : Function.Injective F) (s : CompositionSeries M.StableLattice) :
    CompositionSeries N.StableLattice where
  length := s.length
  toFun i := stableMap F hF (s i)
  step i := covBy_map_of_leftInverse (stableMap F hF) (stableComap F hF) (stableMap_mono F hF)
    (stableComap_mono F hF) (stableComap_stableMap F hF hinj) (covBy_step s i)
    fun c _ hc => stableMap_stableComap F hF c
      ((show c.val ≤ (stableMap F hF (s i.succ)).val from hc.le).trans LinearMap.map_le_range)

theorem factorSum_seriesMap (hinj : Function.Injective F) (s : CompositionSeries M.StableLattice) :
    factorSum τ N (seriesMap F hF hinj s) = factorSum τ M s := by
  refine Finset.sum_congr rfl fun i _ => (hτ _ _ ?_).symm
  refine isEquivalent_subquotient F hF _ _ _ _ (fun x hx => Submodule.mem_map_of_mem hx)
    (fun y hy => ?_) (fun x _ => ?_)
  · obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, by rw [sub_self]; exact Submodule.zero_mem _⟩
  · refine ⟨fun h => ?_, fun h => Submodule.mem_map_of_mem h⟩
    obtain ⟨x', hx', hxx'⟩ := h
    rwa [← hinj hxx']

omit hτ in
/-- A composition series of stable subspaces in the range of an injective intertwiner, pulled
back along it. -/
def seriesComap (hinj : Function.Injective F) (t : CompositionSeries N.StableLattice)
    (ht : ∀ i, (t i).val ≤ LinearMap.range F) : CompositionSeries M.StableLattice where
  length := t.length
  toFun i := stableComap F hF (t i)
  step i := covBy_of_map_covBy (stableMap F hF) (stableComap F hF) (stableMap_mono F hF)
    (stableComap_mono F hF) (stableComap_stableMap F hF hinj) (by
      rw [stableMap_stableComap F hF _ (ht _), stableMap_stableComap F hF _ (ht _)]
      exact covBy_step t i)

theorem factorSum_seriesComap (hinj : Function.Injective F) (t : CompositionSeries N.StableLattice)
    (ht : ∀ i, (t i).val ≤ LinearMap.range F) :
    factorSum τ M (seriesComap F hF hinj t ht) = factorSum τ N t := by
  refine Finset.sum_congr rfl fun i _ => hτ _ _ ?_
  refine isEquivalent_subquotient F hF _ _ _ _ (fun x hx => hx) (fun y hy => ?_)
    (fun x _ => Iff.rfl)
  obtain ⟨x, rfl⟩ := ht _ hy
  exact ⟨x, hy, by rw [sub_self]; exact Submodule.zero_mem _⟩

omit hτ in
/-- A composition series pulled back along a surjective intertwiner. -/
def seriesComapOfSurjective (hsurj : Function.Surjective F)
    (t : CompositionSeries N.StableLattice) : CompositionSeries M.StableLattice where
  length := t.length
  toFun i := stableComap F hF (t i)
  step i := covBy_map_of_leftInverse (stableComap F hF) (stableMap F hF) (stableComap_mono F hF)
    (stableMap_mono F hF) (stableMap_stableComap_of_surjective F hF hsurj) (covBy_step t i)
    fun c hc _ => stableComap_stableMap_of_le F hF c
      ((LinearMap.ker_le_comap F).trans (show (stableComap F hF _).val ≤ c.val from hc.le))

theorem factorSum_seriesComapOfSurjective (hsurj : Function.Surjective F)
    (t : CompositionSeries N.StableLattice) :
    factorSum τ M (seriesComapOfSurjective F hF hsurj t) = factorSum τ N t := by
  refine Finset.sum_congr rfl fun i _ => hτ _ _ ?_
  refine isEquivalent_subquotient F hF _ _ _ _ (fun x hx => hx) (fun y hy => ?_)
    (fun x _ => Iff.rfl)
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨x, hy, by rw [sub_self]; exact Submodule.zero_mem _⟩

end Series

end FactorSum

end GKModule

open GKModule

/-- **Factor sums on the Grothendieck group.** Let `τ` be a function on `(𝔤_ℂ, K)`-modules with
values in an additive group, constant on equivalence classes. There is an additive map on the
Grothendieck group of finite-length Harish-Chandra modules sending the class of `X` to the sum of
`τ` over the subquotients of any composition series of `X`. -/
theorem exists_addMonoidHom_factorSum {A : Type*} [AddCommGroup A]
    (τ : GKModule.{u, v, w} R → A)
    (hτ : ∀ Y Y' : GKModule.{u, v, w} R, Y.IsEquivalent Y' → τ Y = τ Y') :
    ∃ Θ : grothendieckGroup.{u, v, w} R →+ A,
      ∀ (X : FiniteLengthHarishChandraModule.{u, v, w} R)
        (s : CompositionSeries X.val.StableLattice), s.head = ⊥ → s.last = ⊤ →
        Θ (grothendieckGroup.ofObject R X) = factorSum τ X.val s := by
  have hex : ∀ X : FiniteLengthHarishChandraModule.{u, v, w} R,
      ∃ s : CompositionSeries X.val.StableLattice, s.head = ⊥ ∧ s.last = ⊤ := fun X =>
    gkCompositionSeries X.val.compactAction X.val.lieAction X.2.2.1 X.2.2.2 ⊥ ⊤ bot_le
  let θ : FiniteLengthHarishChandraModule.{u, v, w} R → A := fun X =>
    factorSum τ X.val (hex X).choose
  have hθ : ∀ (X : FiniteLengthHarishChandraModule.{u, v, w} R)
      (s : CompositionSeries X.val.StableLattice), s.head = ⊥ → s.last = ⊤ →
      θ X = factorSum τ X.val s := fun X s hs ht =>
    factorSum_eq τ hτ X.val _ s ((hex X).choose_spec.1.trans hs.symm)
      ((hex X).choose_spec.2.trans ht.symm)
  have hiso : ∀ X Y : FiniteLengthHarishChandraModule.{u, v, w} R,
      X.val.IsEquivalent Y.val → θ X = θ Y := by
    rintro X Y ⟨e, he⟩
    obtain ⟨s, hs, ht⟩ := hex X
    rw [hθ X s hs ht, hθ Y (seriesMap e.toLinearMap he e.injective s) ?_ ?_,
      factorSum_seriesMap τ hτ]
    · change stableMap e.toLinearMap he s.head = ⊥
      rw [hs]
      exact Subtype.ext (Submodule.map_bot _)
    · change stableMap e.toLinearMap he s.last = ⊤
      rw [ht]
      exact Subtype.ext (by
        change (⊤ : Submodule ℂ X.val.Space).map e.toLinearMap = ⊤
        rw [Submodule.map_top, LinearMap.range_eq_top]
        exact e.surjective)
  have hadd : ∀ (X Y Z : FiniteLengthHarishChandraModule.{u, v, w} R)
      (f : X.val.Space →ₗ[ℂ] Y.val.Space) (g : Y.val.Space →ₗ[ℂ] Z.val.Space),
      GKModule.IsShortExact f g → θ Y = θ X + θ Z := by
    rintro X Y Z f g ⟨hf, hg, hinj, hsurj, hex'⟩
    obtain ⟨s, hs, hs'⟩ := hex X
    obtain ⟨t, ht, ht'⟩ := hex Z
    let p := seriesMap f hf hinj s
    let q := seriesComapOfSurjective g hg hsurj t
    have hpq : p.last = q.head := by
      change stableMap f hf s.last = stableComap g hg t.head
      rw [hs', ht]
      refine Subtype.ext ?_
      change (⊤ : Submodule ℂ X.val.Space).map f = (⊥ : Submodule ℂ Z.val.Space).comap g
      rw [Submodule.map_top, hex', Submodule.comap_bot]
    rw [hθ X s hs hs', hθ Z t ht ht', hθ Y (p.smash q hpq) ?_ ?_, factorSum_smash,
      factorSum_seriesMap τ hτ, factorSum_seriesComapOfSurjective τ hτ]
    · rw [RelSeries.head_smash]
      change stableMap f hf s.head = ⊥
      rw [hs]
      exact Subtype.ext (Submodule.map_bot _)
    · rw [RelSeries.last_smash]
      change stableComap g hg t.last = ⊤
      rw [ht']
      exact Subtype.ext (Submodule.comap_top _)
  let cls : HarishChandraIsoClass.{u, v, w} R → A := Quotient.lift θ fun X Y h => hiso X Y h
  have hgen : ∀ X : FiniteLengthHarishChandraModule.{u, v, w} R,
      extend cls (generator (harishChandraIsoClass X)) = θ X := by
    intro X
    simp only [extend, generator]
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  have hle : grothendieckRelations.{u, v, w} R ≤ LinearMap.ker (extend cls) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨X, Y, Z, f, g, hses, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hgen]
    rw [hadd X Y Z f g hses]
    abel
  refine ⟨((grothendieckRelations.{u, v, w} R).liftQ (extend cls) hle).toAddMonoidHom,
    fun X s hs ht => ?_⟩
  change (grothendieckRelations.{u, v, w} R).liftQ (extend cls) hle
    ((grothendieckRelations.{u, v, w} R).mkQ (generator (harishChandraIsoClass X))) = _
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply, hgen, hθ X s hs ht]

end Langlands.RealReductive
