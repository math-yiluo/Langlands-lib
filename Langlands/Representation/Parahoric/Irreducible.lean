import Langlands.Representation.Parahoric.Biadjunction

/-! # Irreducible induction and the simple-or-zero restriction criterion -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Parahoric

open CategoryTheory SmoothRep
universe u

variable {G L : Type u} [Group G] [Group L] [TopologicalSpace G] [TopologicalSpace L]

private theorem irreducible_pull {X Y : S G} (f : X ⟶ Y) (hf : Function.Bijective (hom f))
    (hY : Y.IsIrreducible) : X.IsIrreducible := by
  unfold SmoothRep.IsIrreducible at hY ⊢
  rw [_root_.Representation.irreducible_iff_isSimpleModule_asModule] at hY ⊢
  exact (LinearMap.isSimpleModule_iff_of_bijective
    (_root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom f)) hf).mpr hY

private theorem simple_nontrivial (X : S G) (hX : X.IsIrreducible) : Nontrivial X := by
  unfold SmoothRep.IsIrreducible at hX
  rw [_root_.Representation.irreducible_iff_isSimpleModule_asModule] at hX
  exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) X.representation.asModule

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- A functor detecting endomorphisms and preserving zero on `X` reflects
simplicity at that nonzero smooth representation. -/
private theorem irreducible_of_detects (F : S G ⥤ S L) (X : S G) [Nontrivial X]
    (hF : Function.Injective (fun f : X ⟶ X => F.map f))
    (h0 : hom (F.map (ofHom (0 : X.representation.IntertwiningMap X.representation))) = 0)
    (hs : (F.obj X).IsIrreducible) : X.IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥,⊤,?_⟩, eq_bot_or_eq_top := ?_ }
  · intro he
    obtain ⟨x,hx⟩ := exists_ne (0 : X)
    apply hx
    change x ∈ (⊥ : Subrepresentation X.representation)
    rw [he]
    exact Submodule.mem_top
  intro W
  let i := SmoothRep.subtype X W
  obtain ⟨p,hp⟩ := extend_map i (subtype_injective X W) (𝟙 _)
  let a := p ≫ i
  have ha : a ≫ a = a := by
    have e : i ≫ p = 𝟙 _ := hom_ext hp
    unfold a
    rw [Category.assoc, ← Category.assoc i p, e, Category.id_comp]
  rcases _root_.Representation.IsIrreducible.injective_or_eq_zero (hom (F.map a)) with hi|hz
  · right
    have he : a = 𝟙 X := by
      apply hF
      change F.map a = F.map (𝟙 X)
      rw [F.map_id]
      apply hom_ext
      intro x
      apply hi
      have he := congrArg (fun f => F.map f) ha
      rw [F.map_comp] at he
      exact congrArg (fun f : F.obj X ⟶ F.obj X => hom f x) he
    apply top_unique
    intro x _
    have he' : (hom p x).val = x := congrArg (fun f : X ⟶ X => hom f x) he
    exact he' ▸ (hom p x).property
  · left
    have he : a = ofHom (0 : X.representation.IntertwiningMap X.representation) := by
      apply hF
      apply hom_ext
      intro x
      rw [hz, h0]
    apply bot_unique
    intro x hx
    let z : subrepresentation X W := ⟨x,hx⟩
    have he' : hom i (hom p (hom i z)) = 0 := congrArg (fun f : X ⟶ X => hom f x) he
    rw [hp] at he'
    exact he'

namespace Pair
variable {ι : L →* G} (D : Pair ι)
  [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]

omit [T2Space L] [TotallyDisconnectedSpace L] in
theorem ind_nontrivial (h : D.IsProduct) (M : S L) [Nontrivial M] : Nontrivial (D.ind.obj M) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  obtain ⟨f,hf⟩ := D.ind_eval_surjective h M x
  refine ⟨f,0,fun he => hx ?_⟩
  rw [← hf, he]
  exact map_zero (ev ι M 1)

/-- Induction takes irreducibles to irreducibles. -/
theorem ind_irreducible (h : D.IsProduct) (M : S L) (hM : M.IsIrreducible) :
    (D.ind.obj M).IsIrreducible := by
  let := simple_nontrivial _ hM
  let := D.ind_nontrivial h M
  apply irreducible_of_detects D.res (D.ind.obj M) (fun _ _ he => D.res_ext he)
  · ext x
    rfl
  · exact irreducible_pull _ (D.rightCounit_bijective h M) hM

/-- On a simple object whose restriction is nonzero, the actual left counit
is a bijective intertwiner. -/
theorem leftCounit_bijective (h : D.IsProduct) (N : S G) (hN : N.IsIrreducible)
    [Nontrivial (D.res.obj N)] : Function.Bijective (hom ((D.leftAdj h).counit.app N)) := by
  let := D.ind_nontrivial h (D.res.obj N)
  have hi : Function.Injective (hom ((D.leftAdj h).counit.app N)) := by
    apply Function.LeftInverse.injective (g := hom (D.rightAdj.unit.app N))
    intro x
    exact congrArg (fun f : D.ind.obj (D.res.obj N) ⟶ D.ind.obj (D.res.obj N) => hom f x)
      (D.counit_unit h N)
  refine ⟨hi, ?_⟩
  let : ((𝟭 (S G)).obj N).representation.IsIrreducible := hN
  rcases _root_.Representation.IsIrreducible.surjective_or_eq_zero
    (hom ((D.leftAdj h).counit.app N)) with hs|hz
  · exact hs
  obtain ⟨x,hx⟩ := exists_ne (0 : D.ind.obj (D.res.obj N))
  exact (hx (hi (by rw [hz]; rfl))).elim

theorem leftCounit_isIso (h : D.IsProduct) (N : S G) (hN : N.IsIrreducible)
    [Nontrivial (D.res.obj N)] : IsIso ((D.leftAdj h).counit.app N) :=
  isIso_of_bijective _ (D.leftCounit_bijective h N hN)

theorem res_irreducible (h : D.IsProduct) (N : S G) (hN : N.IsIrreducible)
    [Nontrivial (D.res.obj N)] : (D.res.obj N).IsIrreducible := by
  apply irreducible_of_detects D.ind (D.res.obj N)
  · intro f g he
    apply (cancel_epi ((D.resIndIso h).hom.app (D.res.obj N))).mp
    have hf := (D.resIndIso h).hom.naturality f
    have hg := (D.resIndIso h).hom.naturality g
    simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map] at hf hg
    change D.ind.map f = D.ind.map g at he
    rw [← hf, ← hg, he]
  · ext x
    rfl
  · exact irreducible_pull _ (D.leftCounit_bijective h N hN) hN

/-- Restriction of an irreducible is zero or irreducible, with counit
isomorphism in the latter case. -/
theorem res_simple_or_zero (h : D.IsProduct) (N : S G) (hN : N.IsIrreducible) :
    Subsingleton (D.res.obj N) ∨
      ((D.res.obj N).IsIrreducible ∧ IsIso ((D.leftAdj h).counit.app N)) := by
  rcases subsingleton_or_nontrivial (D.res.obj N) with hs|hn
  · exact Or.inl hs
  exact Or.inr ⟨D.res_irreducible h N hN, D.leftCounit_isIso h N hN⟩

/-- Recovery of a simple object on which restriction is nonzero. -/
def recoveryIso (h : D.IsProduct) (N : S G) (hN : N.IsIrreducible)
    [Nontrivial (D.res.obj N)] : D.ind.obj (D.res.obj N) ≅ N where
  hom := (D.leftAdj h).counit.app N
  inv := D.rightAdj.unit.app N
  hom_inv_id := D.counit_unit h N
  inv_hom_id := by
    let := D.leftCounit_isIso h N hN
    apply (cancel_epi ((D.leftAdj h).counit.app N)).mp
    rw [← Category.assoc, D.counit_unit h, Category.id_comp]
    exact (Category.comp_id ((D.leftAdj h).counit.app N)).symm

theorem nontrivial_res_iff_ind (h : D.IsProduct) (N : S G) (hN : N.IsIrreducible) :
    Nontrivial (D.res.obj N) ↔ ∃ M : S L, M.IsIrreducible ∧ Nonempty (D.ind.obj M ≅ N) := by
  constructor
  · intro hn
    exact ⟨_, D.res_irreducible h N hN, ⟨D.recoveryIso h N hN⟩⟩
  rintro ⟨M,hM,⟨e⟩⟩
  let := simple_nontrivial M hM
  let i : D.res.obj N ≅ M := D.res.mapIso e.symm ≪≫ (D.resIndIso h).app M
  exact (SmoothRep.equivOfIso i).symm.injective.nontrivial

end Pair
end Langlands.Parahoric
