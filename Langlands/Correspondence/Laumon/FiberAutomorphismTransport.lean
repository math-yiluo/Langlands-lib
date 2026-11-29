import Langlands.Correspondence.Laumon.CoverStabilizer
import WeilConjectures.AlgebraicGeometry.Sites.EtalePointFieldExtension
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.PathTransport

/-!
# Automorphisms of fibre functors at geometric points with different fields

Let `s : Spec Ω ⟶ Y` be a geometric point of a scheme and `ψ : Ω →+* Ω'` a homomorphism of
separably closed fields. The fibres of a finite étale cover of `Y` at `s` and at
`s' = Spec ψ ≫ s` are identified by composition with `Spec ψ`, so the automorphism groups of the
two fibre functors, the fundamental groups `π₁(Y, s)` and `π₁(Y, s')`, are identified. This
module expresses the identification as a relation `ActRel ψ b b'` between automorphisms `b` of
the fibre functor at `s` and `b'` of the fibre functor at `s'`, defined through the underlying
morphisms of the points of the fibres. The relation is also meaningful for `ψ = id` and two
geometric points that are equal without being syntactically the same, which serves to compare
the homomorphisms `pullbackPathHom` of weil-conjectures along the two sides of a commutative
square.
-/

noncomputable section

universe u

open CategoryTheory Limits PreGaloisCategory Langlands.CategoryTheory.Galois

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {Y : Scheme.{u}} {Ω Ω' Ω'' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω']
  [IsSepClosed Ω'] [Field Ω''] [IsSepClosed Ω'']

omit [IsSepClosed Ω'] in
/-- The composite of `Spec ψ` and a point of the fibre at `s` lies over `Spec ψ ≫ s`. -/
theorem specMap_comp_left_comp (ψ : Ω →+* Ω') (s : Spec (.of Ω) ⟶ Y) (P : Y.FiniteEtale)
    (z : (fiber s).obj P) :
    (Spec.map (CommRingCat.ofHom ψ) ≫ z.left) ≫ P.obj.hom = Spec.map (CommRingCat.ofHom ψ) ≫ s :=
  (Category.assoc _ _ _).trans
    (congrArg (Spec.map (CommRingCat.ofHom ψ) ≫ ·) (fiber_left_comp s z))

/-- A point of the fibre of a finite étale cover at `Spec ψ ≫ s` factors uniquely through a point
of the fibre at `s`. -/
theorem existsUnique_specMap_comp_left (ψ : Ω →+* Ω') (s : Spec (.of Ω) ⟶ Y) (P : Y.FiniteEtale)
    (z' : (fiber (Spec.map (CommRingCat.ofHom ψ) ≫ s)).obj P) :
    ∃! z : (fiber s).obj P, Spec.map (CommRingCat.ofHom ψ) ≫ z.left = z'.left := by
  obtain ⟨w, ⟨hw₁, hw₂⟩, hw⟩ := existsUnique_lift_of_isSepClosed s
    (Spec.map (CommRingCat.ofHom ψ)) P.obj z'.left (fiber_left_comp _ z')
  refine ⟨fiberMk s P w hw₁, hw₂, fun z hz => fiber_ext s ?_⟩
  exact hw z.left ⟨fiber_left_comp s z, hz⟩

/-- Composition with `Spec ψ` is injective on the points of a fibre. -/
theorem left_injective_of_specMap_comp (ψ : Ω →+* Ω') (s : Spec (.of Ω) ⟶ Y) (P : Y.FiniteEtale)
    {z₁ z₂ : (fiber s).obj P}
    (h : Spec.map (CommRingCat.ofHom ψ) ≫ z₁.left = Spec.map (CommRingCat.ofHom ψ) ≫ z₂.left) :
    z₁ = z₂ := by
  let z' : (fiber (Spec.map (CommRingCat.ofHom ψ) ≫ s)).obj P :=
    fiberMk _ P (Spec.map (CommRingCat.ofHom ψ) ≫ z₁.left) (specMap_comp_left_comp ψ s P z₁)
  obtain ⟨z, -, hz⟩ := existsUnique_specMap_comp_left ψ s P z'
  exact (hz z₁ rfl).trans (hz z₂ h.symm).symm

/-- The relation between an automorphism `b` of the fibre functor at `s : Spec Ω ⟶ Y` and an
automorphism `b'` of the fibre functor at `s' : Spec Ω' ⟶ Y`, along a homomorphism
`ψ : Ω →+* Ω'`: whenever a point `z'` of a fibre at `s'` is the composite of `Spec ψ` and a point
`z` of the fibre at `s`, the point `b' • z'` is the composite of `Spec ψ` and `b • z`. It is used
when `s' = Spec ψ ≫ s`. -/
def ActRel (ψ : Ω →+* Ω') {s : Spec (.of Ω) ⟶ Y} {s' : Spec (.of Ω') ⟶ Y}
    (b : Aut (fiber s)) (b' : Aut (fiber s')) : Prop :=
  ∀ (P : Y.FiniteEtale) (z : (fiber s).obj P) (z' : (fiber s').obj P),
    z'.left = Spec.map (CommRingCat.ofHom ψ) ≫ z.left →
      (b' • z').left = Spec.map (CommRingCat.ofHom ψ) ≫ (b • z).left

namespace ActRel

variable {ψ : Ω →+* Ω'} {s : Spec (.of Ω) ⟶ Y} {s' : Spec (.of Ω') ⟶ Y}

/-- The identities are related. -/
theorem one : ActRel ψ (1 : Aut (fiber s)) (1 : Aut (fiber s')) := fun _ _ _ h => h

/-- Products of related automorphisms are related. -/
theorem mul {b₁ b₂ : Aut (fiber s)} {b₁' b₂' : Aut (fiber s')} (h₁ : ActRel ψ b₁ b₁')
    (h₂ : ActRel ψ b₂ b₂') : ActRel ψ (b₁ * b₂) (b₁' * b₂') := by
  intro P z z' hz
  rw [mul_smul, mul_smul]
  exact h₁ P _ _ (h₂ P z z' hz)

/-- Inverses of related automorphisms are related. -/
theorem inv (hs : s' = Spec.map (CommRingCat.ofHom ψ) ≫ s) {b : Aut (fiber s)}
    {b' : Aut (fiber s')} (h : ActRel ψ b b') : ActRel ψ b⁻¹ b'⁻¹ := by
  subst hs
  intro P z z' hz
  obtain ⟨w, hw, -⟩ := existsUnique_specMap_comp_left ψ s P (b'⁻¹ • z')
  have h1 := h P w (b'⁻¹ • z') hw.symm
  rw [smul_inv_smul, hz] at h1
  have h2 : b • w = z := (left_injective_of_specMap_comp ψ s P h1).symm
  rw [← hw, ← h2, inv_smul_smul]

/-- Related automorphisms act trivially on the same fibres. -/
theorem mem_fiberKernel_iff (hs : s' = Spec.map (CommRingCat.ofHom ψ) ≫ s) {b : Aut (fiber s)}
    {b' : Aut (fiber s')} (h : ActRel ψ b b') (P : Y.FiniteEtale) :
    b ∈ fiberKernel (fiber s) P ↔ b' ∈ fiberKernel (fiber s') P := by
  subst hs
  rw [Langlands.CategoryTheory.Galois.mem_fiberKernel_iff,
    Langlands.CategoryTheory.Galois.mem_fiberKernel_iff]
  constructor
  · intro hb z'
    obtain ⟨z, hz, -⟩ := existsUnique_specMap_comp_left ψ s P z'
    refine fiber_ext _ ?_
    rw [h P z z' hz.symm, hb z, hz]
  · intro hb z
    let z' : (fiber (Spec.map (CommRingCat.ofHom ψ) ≫ s)).obj P :=
      fiberMk _ P (Spec.map (CommRingCat.ofHom ψ) ≫ z.left) (specMap_comp_left_comp ψ s P z)
    have h1 := h P z z' rfl
    rw [hb z'] at h1
    exact (left_injective_of_specMap_comp ψ s P h1).symm

/-- An automorphism at `s` is related to at most one automorphism at `s'`. -/
theorem eq_right (hs : s' = Spec.map (CommRingCat.ofHom ψ) ≫ s) {b : Aut (fiber s)}
    {b₁' b₂' : Aut (fiber s')} (h₁ : ActRel ψ b b₁') (h₂ : ActRel ψ b b₂') : b₁' = b₂' := by
  have h := (h₁.inv hs).mul h₂
  rw [inv_mul_cancel] at h
  have h1 : b₁'⁻¹ * b₂' = 1 := eq_one_of_forall_mem_fiberKernel (fiber s') fun P =>
    (h.mem_fiberKernel_iff hs P).mp (Subgroup.one_mem _)
  exact inv_mul_eq_one.mp h1

/-- An automorphism at `s'` is related to at most one automorphism at `s`. -/
theorem eq_left (hs : s' = Spec.map (CommRingCat.ofHom ψ) ≫ s) {b₁ b₂ : Aut (fiber s)}
    {b' : Aut (fiber s')} (h₁ : ActRel ψ b₁ b') (h₂ : ActRel ψ b₂ b') : b₁ = b₂ := by
  have h := (h₁.inv hs).mul h₂
  rw [inv_mul_cancel] at h
  have h1 : b₁⁻¹ * b₂ = 1 := eq_one_of_forall_mem_fiberKernel (fiber s) fun P =>
    (h.mem_fiberKernel_iff hs P).mpr (Subgroup.one_mem _)
  exact inv_mul_eq_one.mp h1

/-- The relation is compatible with composition of field homomorphisms. -/
theorem trans {ψ' : Ω' →+* Ω''} {s'' : Spec (.of Ω'') ⟶ Y}
    (hs : s' = Spec.map (CommRingCat.ofHom ψ) ≫ s) {b : Aut (fiber s)} {b' : Aut (fiber s')}
    {b'' : Aut (fiber s'')} (h : ActRel ψ b b') (h' : ActRel ψ' b' b'') :
    ActRel (ψ'.comp ψ) b b'' := by
  subst hs
  intro P z z'' hz
  have hc : Spec.map (CommRingCat.ofHom (ψ'.comp ψ)) =
      Spec.map (CommRingCat.ofHom ψ') ≫ Spec.map (CommRingCat.ofHom ψ) := by
    rw [← Spec.map_comp]
    rfl
  rw [hc, Category.assoc] at hz ⊢
  let z' : (fiber (Spec.map (CommRingCat.ofHom ψ) ≫ s)).obj P :=
    fiberMk _ P (Spec.map (CommRingCat.ofHom ψ) ≫ z.left) (specMap_comp_left_comp ψ s P z)
  rw [h' P z' z'' hz, h P z z' rfl]

end ActRel

/-- `Spec` of the identity homomorphism is the identity. -/
theorem specMap_ofHom_id (Ω : Type u) [CommRing Ω] :
    Spec.map (CommRingCat.ofHom (RingHom.id Ω)) = 𝟙 (Spec (.of Ω)) :=
  Spec.map_id _

namespace ActRel

variable {s s' s'' : Spec (.of Ω) ⟶ Y}

/-- Every automorphism is related to itself along the identity. -/
theorem refl (b : Aut (fiber s)) : ActRel (RingHom.id Ω) b b := by
  intro P z z' hz
  rw [specMap_ofHom_id, Category.id_comp] at hz ⊢
  rw [fiber_ext s hz]

/-- For equal geometric points, every automorphism of the fibre functor at one is related, along
the identity, to an automorphism of the fibre functor at the other. -/
theorem exists_of_eq (h : s = s') (b : Aut (fiber s)) :
    ∃ b' : Aut (fiber s'), ActRel (RingHom.id Ω) b b' := by
  subst h
  exact ⟨b, refl b⟩

/-- Along the identity the relation is symmetric. -/
theorem symm {b : Aut (fiber s)} {b' : Aut (fiber s')} (h : ActRel (RingHom.id Ω) b b') :
    ActRel (RingHom.id Ω) b' b := by
  intro P z' z hz
  rw [specMap_ofHom_id, Category.id_comp] at hz ⊢
  have h1 := h P z z' (by rw [specMap_ofHom_id, Category.id_comp, hz])
  rw [specMap_ofHom_id, Category.id_comp] at h1
  exact h1.symm

variable {ψ : Ω →+* Ω'} {t t' : Spec (.of Ω') ⟶ Y}

/-- Precomposition of the relation with a relation along the identity. -/
theorem id_trans (hs : s' = s) {b : Aut (fiber s)} {b' : Aut (fiber s')} {c : Aut (fiber t)}
    (h : ActRel (RingHom.id Ω) b b') (h' : ActRel ψ b' c) : ActRel ψ b c := by
  have := h.trans (by rw [specMap_ofHom_id, Category.id_comp, hs]) h'
  rwa [RingHom.comp_id] at this

/-- Composition of the relation with a relation along the identity. -/
theorem trans_id (ht : t = Spec.map (CommRingCat.ofHom ψ) ≫ s) {b : Aut (fiber s)}
    {c : Aut (fiber t)} {c' : Aut (fiber t')} (h : ActRel ψ b c)
    (h' : ActRel (RingHom.id Ω') c c') : ActRel ψ b c' := by
  have := h.trans ht h'
  rwa [RingHom.id_comp] at this

end ActRel

section Existence

variable (ψ : Ω →+* Ω') (s : Spec (.of Ω) ⟶ Y)

/-- The identification of the fibre functor at `s` with the fibre functor at `Spec ψ ≫ s`:
a point `z` goes to `Spec ψ ≫ z`. -/
def fiberExtendIso : fiber s ≅ fiber (Spec.map (CommRingCat.ofHom ψ) ≫ s) :=
  NatIso.ofComponents (fun P => FintypeCat.equivEquivIso (Equiv.ofBijective
      (fun z : (fiber s).obj P => (fiberMk (Spec.map (CommRingCat.ofHom ψ) ≫ s) P
        (Spec.map (CommRingCat.ofHom ψ) ≫ z.left) (specMap_comp_left_comp ψ s P z) :
          (fiber (Spec.map (CommRingCat.ofHom ψ) ≫ s)).obj P))
      ⟨fun z₁ z₂ h => left_injective_of_specMap_comp ψ s P (congrArg (fun w => w.left) h),
        fun z' => by
          obtain ⟨z, hz, -⟩ := existsUnique_specMap_comp_left ψ s P z'
          exact ⟨z, fiber_ext _ hz⟩⟩))
    (fun {P Q} φ => by
      ext z
      refine fiber_ext _ ?_
      change Spec.map (CommRingCat.ofHom ψ) ≫ z.left ≫ φ.hom.left =
        (Spec.map (CommRingCat.ofHom ψ) ≫ z.left) ≫ φ.hom.left
      exact (Category.assoc _ _ _).symm)

@[simp]
theorem fiberExtendIso_hom_app_left (P : Y.FiniteEtale) (z : (fiber s).obj P) :
    ((fiberExtendIso ψ s).hom.app P z).left = Spec.map (CommRingCat.ofHom ψ) ≫ z.left :=
  rfl

/-- Every automorphism of the fibre functor at `s` is related to an automorphism of the fibre
functor at `Spec ψ ≫ s`. -/
theorem ActRel.exists_right {s' : Spec (.of Ω') ⟶ Y}
    (hs : s' = Spec.map (CommRingCat.ofHom ψ) ≫ s) (b : Aut (fiber s)) :
    ∃ b' : Aut (fiber s'), ActRel ψ b b' := by
  subst hs
  refine ⟨Iso.conjAut (fiberExtendIso ψ s) b, fun P z z' hz => ?_⟩
  have hz' : z' = (fiberExtendIso ψ s).hom.app P z := fiber_ext _ hz
  have hinv : (fiberExtendIso ψ s).inv.app P ((fiberExtendIso ψ s).hom.app P z) = z :=
    ConcreteCategory.congr_hom ((fiberExtendIso ψ s).hom_inv_id_app P) z
  subst hz'
  rw [mulAction_def, Iso.conjAut_hom]
  change ((fiberExtendIso ψ s).hom.app P (b.asIso.hom.app P
    ((fiberExtendIso ψ s).inv.app P ((fiberExtendIso ψ s).hom.app P z)))).left = _
  rw [hinv]
  rfl

/-- Every automorphism of the fibre functor at `Spec ψ ≫ s` is related to an automorphism of the
fibre functor at `s`. -/
theorem ActRel.exists_left {s' : Spec (.of Ω') ⟶ Y}
    (hs : s' = Spec.map (CommRingCat.ofHom ψ) ≫ s) (b' : Aut (fiber s')) :
    ∃ b : Aut (fiber s), ActRel ψ b b' := by
  subst hs
  refine ⟨Iso.conjAut (fiberExtendIso ψ s).symm b', fun P z z' hz => ?_⟩
  have hz' : z' = (fiberExtendIso ψ s).hom.app P z := fiber_ext _ hz
  subst hz'
  rw [mulAction_def (F := fiber s), Iso.conjAut_hom]
  change _ = ((fiberExtendIso ψ s).hom.app P ((fiberExtendIso ψ s).inv.app P
    (b'.asIso.hom.app P ((fiberExtendIso ψ s).hom.app P z)))).left
  rw [show (fiberExtendIso ψ s).hom.app P ((fiberExtendIso ψ s).inv.app P
      (b'.asIso.hom.app P ((fiberExtendIso ψ s).hom.app P z))) =
        b'.asIso.hom.app P ((fiberExtendIso ψ s).hom.app P z) from
    ConcreteCategory.congr_hom ((fiberExtendIso ψ s).inv_hom_id_app P) _]
  rfl

end Existence

section Pullback

variable {X : Scheme.{u}} (f : X ⟶ Y)

/-- The action of `pullbackPathHom f y a` on a point `z` of a fibre at `y ≫ f`: the first
projection of the image under `a` of the point `(z, y)` of the base change. -/
theorem pullbackPathHom_smul_left (y : Spec (.of Ω) ⟶ X) (a : Aut (fiber y)) (P : Y.FiniteEtale)
    (z : (fiber (y ≫ f)).obj P) :
    (pullbackPathHom f y a • z).left =
      (a • (show (fiber y).obj ((pullback f).obj P) from
        (pullbackFiberIso f y).inv.app P z)).left ≫ Limits.pullback.fst P.obj.hom f :=
  rfl

/-- The homomorphisms `pullbackPathHom f` at `y` and at `y' = Spec ψ ≫ y` preserve the
relation. -/
theorem ActRel.pullbackPathHom {ψ : Ω →+* Ω'} {y : Spec (.of Ω) ⟶ X} {y' : Spec (.of Ω') ⟶ X}
    (hy : y' = Spec.map (CommRingCat.ofHom ψ) ≫ y) {a : Aut (fiber y)} {a' : Aut (fiber y')}
    (h : ActRel ψ a a') :
    ActRel ψ (FiniteEtale.pullbackPathHom f y a) (FiniteEtale.pullbackPathHom f y' a') := by
  intro P z z' hz
  rw [pullbackPathHom_smul_left, pullbackPathHom_smul_left]
  have hw : ((pullbackFiberIso f y').inv.app P z').left =
      Spec.map (CommRingCat.ofHom ψ) ≫ ((pullbackFiberIso f y).inv.app P z).left := by
    rw [pullbackFiberIso_inv_app_left, pullbackFiberIso_inv_app_left]
    apply Limits.pullback.hom_ext
    · exact (Limits.pullback.lift_fst _ _ _).trans (hz.trans
        ((congrArg (fun m => Spec.map (CommRingCat.ofHom ψ) ≫ m)
          (Limits.pullback.lift_fst z.left y (fiber_left_comp _ z)).symm).trans
            (Category.assoc _ _ _).symm))
    · exact (Limits.pullback.lift_snd _ _ _).trans (hy.trans
        ((congrArg (fun m => Spec.map (CommRingCat.ofHom ψ) ≫ m)
          (Limits.pullback.lift_snd z.left y (fiber_left_comp _ z)).symm).trans
            (Category.assoc _ _ _).symm))
  rw [h _ _ _ hw]
  exact Category.assoc _ _ _

/-- The homomorphism along a composite and the composite of the homomorphisms give related
automorphisms. -/
theorem actRel_pullbackPathHom_comp {Z : Scheme.{u}} (g : Y ⟶ Z) (y : Spec (.of Ω) ⟶ X)
    (a : Aut (fiber y)) :
    ActRel (RingHom.id Ω) (pullbackPathHom g (y ≫ f) (pullbackPathHom f y a))
      (pullbackPathHom (f ≫ g) y a) := by
  intro P z z' hz
  rw [specMap_ofHom_id, Category.id_comp] at hz ⊢
  have key := congrArg (fun τ : fiber (y ≫ f ≫ g) ≅ fiber (y ≫ f ≫ g) => (τ.hom.app P z').left)
    (pullbackPathIso_comp f g a.asIso)
  simp only [Iso.trans_hom, NatTrans.comp_app, FintypeCat.comp_apply] at key
  rw [eqToIso_fiber_hom_app_left (Category.assoc y f g)] at key
  have hz0 : (eqToIso (congrArg fiber (Category.assoc y f g)).symm).hom.app P z' = z := by
    refine fiber_ext _ ?_
    rw [eqToIso_fiber_hom_app_left (Category.assoc y f g).symm, hz]
  rw [hz0] at key
  exact key

/-- Equal morphisms give related automorphisms. -/
theorem actRel_pullbackPathHom_of_eq {f f' : X ⟶ Y} (hf : f = f') (y : Spec (.of Ω) ⟶ X)
    (a : Aut (fiber y)) :
    ActRel (RingHom.id Ω) (pullbackPathHom f y a) (pullbackPathHom f' y a) := by
  subst hf
  exact ActRel.refl _

end Pullback

end AlgebraicGeometry.Scheme.FiniteEtale
