import Langlands.Geometry.Perverse.OpenClosedCut
import Langlands.Geometry.Perverse.SeparatedDirectImageProof
import Langlands.Geometry.Perverse.TStructureProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleClosedPushforward

/-! # Gluing by adjunction and the octahedral axiom -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj CategoryTheory.Functor
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

private theorem compareFibres {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (T S : Triangle D) (hT : T ∈ distTriang D) (hS : S ∈ distTriang D)
    (b : T.obj₂ ≅ S.obj₂) (c : T.obj₃ ≅ S.obj₃)
    (comm : T.mor₂ ≫ c.hom = b.hom ≫ S.mor₂) : Nonempty (T.obj₁ ≅ S.obj₁) := by
  obtain ⟨a, ha, ha'⟩ := complete_distinguished_triangle_morphism₁ T S hT hS b.hom c.hom comm
  let φ : T ⟶ S := ⟨a, b.hom, c.hom, ha, comm, ha'⟩
  have : IsIso a := isIso₁_of_isIso₂₃ φ hT hS b.isIso_hom c.isIso_hom
  exact ⟨asIso a⟩

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{u}}

/-- A right orthogonal is extension closed, tested in the ambient category. -/
theorem ge_extension (n : ℤ) (A B C : Db ℓ X)
    {f : A.obj ⟶ B.obj} {g : B.obj ⟶ C.obj} {h : C.obj ⟶ A.obj⟦(1 : ℤ)⟧}
    (hd : Triangle.mk f g h ∈ distTriang _) (ha : ge ℓ X n A) (hc : ge ℓ X n C) : ge ℓ X n B := by
  intro L hL t
  have ht : t.hom ≫ g = 0 := congrArg (fun u : L ⟶ C ↦ u.hom)
    (hc L hL (ObjectProperty.homMk (t.hom ≫ g)))
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₂ _ hd t.hom ht
  have hzero : s = 0 := congrArg (fun u : L ⟶ A ↦ u.hom) (ha L hL (ObjectProperty.homMk s))
  apply ObjectProperty.hom_ext
  rw [hs, hzero, zero_comp]
  rfl

set_option maxHeartbeats 1600000 in
private theorem removeByAdjunction [TopologicalSpace.NoetherianSpace X]
    (f : Y ⟶ X) (hf : PushStable ℓ f) (hi : IsOpenImmersion f ∨ IsClosedImmersion f)
    (K : Db ℓ X) (n : ℤ) (cut : HasMiddleCutFor ℓ ((pull ℓ f).obj K) n) :
    ∃ (C : Db ℓ X) (B : Db ℓ Y), le ℓ Y n ((pull ℓ f).obj C) ∧ ge ℓ Y (n + 1) B ∧
      ∃ (u : C.obj ⟶ K.obj) (v : K.obj ⟶ ((push ℓ f hf).obj B).obj)
        (w : ((push ℓ f hf).obj B).obj ⟶ C.obj⟦(1 : ℤ)⟧), Triangle.mk u v w ∈ distTriang _ := by
  obtain ⟨A, B, hA, hB, p, q, r, hd⟩ := cut
  let adj := pullPush ℓ f hf
  let q' : (pull ℓ f).obj K ⟶ B := ObjectProperty.homMk q
  let v := adj.homEquiv K B q'
  obtain ⟨C, u, w, ht⟩ := distinguished_cocone_triangle₁ v.hom
  let C' : Db ℓ X := ⟨C, (ProEtale.boundedConstructible _).ext_of_isTriangulatedClosed₁
    _ ht K.property (hf B)⟩
  refine ⟨C', B, ?_, hB, u, v.hom, w, ht⟩
  let F := L((f)^*⟦Profinite.padicAlgClRingObj ℓ⟧)
  have : IsIso adj.counit := isIso_pullPush_counit ℓ f hf hi
  let e := (ProEtale.boundedConstructible (coeff ℓ Y)).ι.mapIso (asIso (adj.counit.app B))
  have eq : (pull ℓ f).map v ≫ adj.counit.app B = q' :=
    (adj.homEquiv K B).symm_apply_apply q'
  have comm : F.map v.hom ≫ e.hom = q := congrArg (fun a : (pull ℓ f).obj K ⟶ B ↦ a.hom) eq
  obtain ⟨s⟩ := compareFibres _ _ (F.map_distinguished _ ht) hd (Iso.refl _) e
    (comm.trans (Category.id_comp _).symm)
  exact (le ℓ Y n).prop_of_iso (ObjectProperty.isoMk _ s.symm) hA

private theorem composeCuts [TopologicalSpace.NoetherianSpace X]
    (n : ℤ) (A C K D E : Db ℓ X) (ha : le ℓ X n A)
    (hd : ge ℓ X (n + 1) D) (he : ge ℓ X (n + 1) E)
    {u : A.obj ⟶ C.obj} {v : C.obj ⟶ D.obj} {w : D.obj ⟶ A.obj⟦(1 : ℤ)⟧}
    {p : C.obj ⟶ K.obj} {q : K.obj ⟶ E.obj} {r : E.obj ⟶ C.obj⟦(1 : ℤ)⟧}
    (h₁ : Triangle.mk u v w ∈ distTriang _) (h₂ : Triangle.mk p q r ∈ distTriang _) :
    HasMiddleCutFor ℓ K n := by
  obtain ⟨B, g, h, h₃⟩ := distinguished_cocone_triangle (u ≫ p)
  let B' : Db ℓ X := ⟨B, (ProEtale.boundedConstructible _).ext_of_isTriangulatedClosed₃
    _ h₃ A.property K.property⟩
  let o := Triangulated.someOctahedron rfl h₁ h₂ h₃
  exact ⟨A, B', ha, ge_extension ℓ _ D B' E o.mem hd he, u ≫ p, g, h, h₃⟩

set_option maxHeartbeats 1600000 in
/-- First cut on the open, then cut the remaining fibre on the closed complement. -/
theorem openClosedCut : OpenClosedCutStatement.{u} := by
  intro k _ ℓ _ hne X a _ _ U Z j _ i _ hc K n hU hZ
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hj := pushStable_of_separated ℓ hne a j
  have hi := pushStable_of_separated ℓ hne a i
  obtain ⟨C, B, hC, hB, p, q, r, ht⟩ :=
    removeByAdjunction ℓ j hj (Or.inl inferInstance) K n hU
  obtain ⟨A, D, hA, hD, u, v, w, hs⟩ :=
    removeByAdjunction ℓ i hi (Or.inr inferInstance) C n (hZ _)
  have cover : ∀ x : X, x ∈ Set.range j.base ∨ x ∈ Set.range i.base := by
    intro x
    change x ∈ (Set.range j.base ⊔ Set.range i.base)
    rw [hc.sup_eq_top]
    exact Set.mem_univ _
  refine composeCuts ℓ n A C K _ _ ((le_iff_of_cover ℓ j a i cover A n).mpr ⟨?_, hA⟩)
    (ge_push ℓ i hi D _ hD) (ge_push ℓ j hj B _ hB) hs ht
  let F := L((j)^*⟦Profinite.padicAlgClRingObj ℓ⟧)
  have hz := isZero_leftDerivedUpperStar_obj_rightDerivedLowerStar_obj_of_disjoint
    (Profinite.padicAlgClRingObj ℓ) j i hc.disjoint D.obj
  have : IsIso (F.map u) := (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hs)).mp hz
  exact (le ℓ U n).prop_of_iso (ObjectProperty.isoMk _ (asIso (F.map u)).symm) hC

end Langlands.Geometry.Perverse
