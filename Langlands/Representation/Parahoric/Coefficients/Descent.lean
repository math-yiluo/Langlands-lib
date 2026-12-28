import Langlands.Representation.Parahoric.Iwahori

/-! # Descent of smooth actions to compatible levels -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Parahoric.Coefficients
open CategoryTheory SmoothRep
universe u u' v w
variable {k : Type v} [Field k]

section Descent
variable {A : Type u} {B : Type u'} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]

/-- A finite-dimensional smooth representation is trivial on an open neighbourhood
of `1`. -/
theorem exists_open_trivial (M : SmoothRep.{v,u,w} k A) [FiniteDimensional k M] :
    ∃ W : Set A, IsOpen W ∧ (1 : A) ∈ W ∧ ∀ a ∈ W, ∀ m : M, M.representation a m = m := by
  let b := Module.finBasis k M
  choose J hJ using fun j => M.isSmooth (b j)
  refine ⟨⋂ j, (J j : Set A), isOpen_iInter_of_finite fun j => (J j).isOpen,
    Set.mem_iInter.mpr fun j => (J j).one_mem, fun a ha m => ?_⟩
  have hb : ∀ j, M.representation a (b j) = b j := fun j =>
    hJ j ⟨a, Set.mem_iInter.mp ha j⟩
  have : M.representation a = LinearMap.id := b.ext fun j => hb j
  rw [this]
  rfl

/-- The action of `B` on a representation of `A` that is trivial on the kernel of a
surjective homomorphism `q : A →* B`. -/
def descendRep (q : A →* B) (hq : Function.Surjective q) (M : SmoothRep.{v,u,w} k A)
    (hM : ∀ a, q a = 1 → ∀ m : M, M.representation a m = m) : Representation k B M :=
  (Units.coeHom (Module.End k M)).comp
    (q.liftOfRightInverse (Function.surjInv hq) (Function.rightInverse_surjInv hq)
      (⟨M.representation.asGroupHom, fun a ha => MonoidHom.mem_ker.mpr (Units.ext (by
        rw [Representation.asGroupHom_apply, Units.val_one]
        exact LinearMap.ext (hM a (MonoidHom.mem_ker.mp ha))))⟩ :
        {g : A →* (Module.End k M)ˣ // q.ker ≤ g.ker}))

omit [TopologicalSpace B] in
/-- The descended action of `q a` is the action of `a`. -/
theorem descendRep_apply (q : A →* B) (hq : Function.Surjective q) (M : SmoothRep.{v,u,w} k A)
    (hM : ∀ a, q a = 1 → ∀ m : M, M.representation a m = m) (a : A) :
    descendRep q hq M hM (q a) = M.representation a := by
  unfold descendRep
  rw [MonoidHom.comp_apply, q.liftOfRightInverse_comp_apply]
  exact Representation.asGroupHom_apply _ a

/-- A smooth representation of `A` trivial on the kernel of a surjection `q` onto a
discrete group `B`, as a smooth representation of `B`. -/
def descend [DiscreteTopology B] (q : A →* B) (hq : Function.Surjective q) (M : SmoothRep.{v,u,w} k A)
    (hM : ∀ a, q a = 1 → ∀ m : M, M.representation a m = m) : SmoothRep.{v,u',w} k B :=
  SmoothRep.of (descendRep q hq M hM) fun m => ⟨⟨⊥, isOpen_discrete _⟩, fun b => by
    have hb : b.val = 1 := Subgroup.mem_bot.mp b.property
    have h1 : descendRep q hq M hM b.val = 1 := by rw [hb, map_one]
    exact LinearMap.congr_fun h1 m⟩

/-- Inflating the descended representation gives back the original one. -/
def descendIso [DiscreteTopology B] (q : A →* B) (hq : Function.Surjective q)
    (hc : Continuous q) (M : SmoothRep.{v,u,w} k A)
    (hM : ∀ a, q a = 1 → ∀ m : M, M.representation a m = m) :
    SmoothRep.of ((descend q hq M hM).representation.comp q)
      (isSmooth_comp q hc (descend q hq M hM).isSmooth) ≅ M :=
  SmoothRep.mkIso (Representation.IntertwiningMap.ofBijective
    { toLinearMap := LinearMap.id
      isIntertwining' := fun a => LinearMap.ext fun m => by
        change descendRep q hq M hM (q a) m = M.representation a m
        rw [descendRep_apply] }
    Function.bijective_id)

variable [DiscreteTopology B] (q : A →* B) (hq : Function.Surjective q)
  {M N R : SmoothRep.{v,u,w} k A}
  (hM : ∀ a, q a = 1 → ∀ m : M, M.representation a m = m)
  (hN : ∀ a, q a = 1 → ∀ n : N, N.representation a n = n)
  (hR : ∀ a, q a = 1 → ∀ r : R, R.representation a r = r)

/-- Descent preserves the underlying linear map. -/
def descendMap (f : M ⟶ N) : descend q hq M hM ⟶ descend q hq N hN := ofHom
  { toLinearMap := (hom f).toLinearMap
    isIntertwining' := by
      intro b
      obtain ⟨a,rfl⟩ := hq b
      apply LinearMap.ext
      intro m
      change hom f (descendRep q hq M hM (q a) m) = descendRep q hq N hN (q a) (hom f m)
      rw [descendRep_apply, descendRep_apply]
      exact (hom f).isIntertwining _ _ a m }

theorem descendMap_apply (f : M ⟶ N) (m : M) : hom (descendMap q hq hM hN f) m = hom f m := rfl

theorem descendMap_id : descendMap q hq hM hM (𝟙 M) = 𝟙 _ := rfl

theorem descendMap_comp (f : M ⟶ N) (g : N ⟶ R) :
    descendMap q hq hM hR (f ≫ g) = descendMap q hq hM hN f ≫ descendMap q hq hN hR g := rfl

theorem descendIso_apply (hc : Continuous q) (m : M) :
    hom (descendIso q hq hc M hM).hom m = m := rfl

theorem descendIso_inv_apply (hc : Continuous q) (m : M) :
    hom (descendIso q hq hc M hM).inv m = m := by
  let e := descendIso q hq hc M hM
  exact congrArg (fun f => hom f m) e.inv_hom_id

theorem descend_finite [FiniteDimensional k M] : FiniteDimensional k (descend q hq M hM) :=
  inferInstanceAs (FiniteDimensional k M)

end Descent

variable {G : Type u} [Group G] [TopologicalSpace G] (I : Iwahori G)

/-- A finite-dimensional smooth representation of `L` is trivial on `L ⊓ K i` for
some level `i`. -/
theorem exists_level_trivialL (M : SmoothRep.{v,u,w} k I.L) [FiniteDimensional k M] :
    ∃ i, ∀ l : I.L, l.val ∈ I.K i → ∀ m : M, M.representation l m = m := by
  obtain ⟨W, hW, h1, hWM⟩ := exists_open_trivial M
  obtain ⟨W', hW', hWeq⟩ := isOpen_induced_iff.mp hW
  have h1' : (1 : G) ∈ W' := by
    rw [← hWeq] at h1
    exact h1
  obtain ⟨i, -, hi⟩ := I.basis.mem_iff.mp (hW'.mem_nhds h1')
  refine ⟨i, fun l hl => hWM l ?_⟩
  rw [← hWeq]
  exact hi hl

/-- A finite-dimensional smooth representation of `G` is trivial on some `K i`. -/
theorem exists_level_trivialG (N : SmoothRep.{v,u,w} k G) [FiniteDimensional k N] :
    ∃ i, ∀ g ∈ I.K i, ∀ n : N, N.representation g n = n := by
  obtain ⟨W, hW, h1, hWN⟩ := exists_open_trivial N
  obtain ⟨i, -, hi⟩ := I.basis.mem_iff.mp (hW.mem_nhds h1)
  exact ⟨i, fun g hg => hWN g (hi hg)⟩

end Langlands.Parahoric.Coefficients
