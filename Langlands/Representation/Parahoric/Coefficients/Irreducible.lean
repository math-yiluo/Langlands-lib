import Langlands.Representation.Parahoric.Coefficients.Biadjunction

/-! # Simple induction and recovery by the counit -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Parahoric.Coefficients

open CategoryTheory SmoothRep Compact
universe u v

variable {k : Type v} [Field k] {G L : Type u} [Group G] [Group L] [TopologicalSpace G] [TopologicalSpace L]

private theorem irreducible_pull {X Y : S k G} (f : X ⟶ Y) (hf : Function.Bijective (hom f))
    (hY : Y.IsIrreducible) : X.IsIrreducible := by
  unfold SmoothRep.IsIrreducible at hY ⊢
  rw [_root_.Representation.irreducible_iff_isSimpleModule_asModule] at hY ⊢
  exact (LinearMap.isSimpleModule_iff_of_bijective
    (_root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom f)) hf).mpr hY

private theorem simple_nontrivial (X : S k G) (hX : X.IsIrreducible) : Nontrivial X := by
  unfold SmoothRep.IsIrreducible at hX
  rw [_root_.Representation.irreducible_iff_isSimpleModule_asModule] at hX
  exact IsSimpleModule.nontrivial (MonoidAlgebra k G) X.representation.asModule

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- A functor detecting endomorphisms and preserving zero on `X` reflects
simplicity at that nonzero smooth representation. -/
private theorem irreducible_of_detects (hG : InvertibleProOrder k G) (F : S k G ⥤ S k L) (X : S k G) [Nontrivial X]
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
  obtain ⟨p,hp⟩ := extend_map hG i (subtype_injective X W) (𝟙 _)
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

variable {ι : L →* G} (D : Pair ι) (hG : InvertibleProOrder k G)
  [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
  (hL : InvertibleProOrder k L)

omit [T2Space L] [TotallyDisconnectedSpace L] in
theorem ind_nontrivial (h : D.IsProduct) (M : S k L) [Nontrivial M] : Nontrivial ((ind D hG).obj M) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  obtain ⟨f,hf⟩ := ind_eval_surjective D hG h M x
  refine ⟨f,0,fun he => hx ?_⟩
  rw [← hf, he]
  exact map_zero (ev ι M 1)

include hL in
/-- Induction takes irreducibles to irreducibles. -/
theorem ind_irreducible (h : D.IsProduct) (M : S k L) (hM : M.IsIrreducible) :
    ((ind D hG).obj M).IsIrreducible := by
  let := simple_nontrivial _ hM
  let := ind_nontrivial D hG h M
  apply irreducible_of_detects hG (res D hG) ((ind D hG).obj M) (fun _ _ he => res_ext D hG hL he)
  · ext x
    rfl
  · exact irreducible_pull _ (rightCounit_bijective D hG hL h M) hM

/-- On a simple object whose restriction is nonzero, the actual left counit
is a bijective intertwiner. -/
theorem leftCounit_bijective (h : D.IsProduct) (N : S k G) (hN : N.IsIrreducible)
    [Nontrivial ((res D hG).obj N)] : Function.Bijective (hom ((leftAdj D hG hL h).counit.app N)) := by
  let := ind_nontrivial D hG h ((res D hG).obj N)
  have hi : Function.Injective (hom ((leftAdj D hG hL h).counit.app N)) := by
    apply Function.LeftInverse.injective (g := hom ((rightAdj D hG hL).unit.app N))
    intro x
    exact congrArg (fun f : (ind D hG).obj ((res D hG).obj N) ⟶ (ind D hG).obj ((res D hG).obj N) => hom f x)
      (counit_unit D hG hL h N)
  refine ⟨hi, ?_⟩
  let : ((𝟭 (S k G)).obj N).representation.IsIrreducible := hN
  rcases _root_.Representation.IsIrreducible.surjective_or_eq_zero
    (hom ((leftAdj D hG hL h).counit.app N)) with hs|hz
  · exact hs
  obtain ⟨x,hx⟩ := exists_ne (0 : (ind D hG).obj ((res D hG).obj N))
  exact (hx (hi (by rw [hz]; rfl))).elim

theorem leftCounit_isIso (h : D.IsProduct) (N : S k G) (hN : N.IsIrreducible)
    [Nontrivial ((res D hG).obj N)] : IsIso ((leftAdj D hG hL h).counit.app N) :=
  isIso_of_bijective _ (leftCounit_bijective D hG hL h N hN)

include hL in
theorem res_irreducible (h : D.IsProduct) (N : S k G) (hN : N.IsIrreducible)
    [Nontrivial ((res D hG).obj N)] : ((res D hG).obj N).IsIrreducible := by
  apply irreducible_of_detects hL (ind D hG) ((res D hG).obj N)
  · intro f g he
    apply (cancel_epi ((resIndIso D hG hL h).hom.app ((res D hG).obj N))).mp
    have hf := (resIndIso D hG hL h).hom.naturality f
    have hg := (resIndIso D hG hL h).hom.naturality g
    simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map] at hf hg
    change (ind D hG).map f = (ind D hG).map g at he
    rw [← hf, ← hg, he]
  · ext x
    rfl
  · exact irreducible_pull _ (leftCounit_bijective D hG hL h N hN) hN

/-- Restriction of an irreducible is zero or irreducible, with counit
isomorphism in the latter case. -/
theorem res_simple_or_zero (h : D.IsProduct) (N : S k G) (hN : N.IsIrreducible) :
    Subsingleton ((res D hG).obj N) ∨
      (((res D hG).obj N).IsIrreducible ∧ IsIso ((leftAdj D hG hL h).counit.app N)) := by
  rcases subsingleton_or_nontrivial ((res D hG).obj N) with hs|hn
  · exact Or.inl hs
  exact Or.inr ⟨res_irreducible D hG hL h N hN, leftCounit_isIso D hG hL h N hN⟩

/-- Recovery of a simple object on which restriction is nonzero. -/
def recoveryIso (h : D.IsProduct) (N : S k G) (hN : N.IsIrreducible)
    [Nontrivial ((res D hG).obj N)] : (ind D hG).obj ((res D hG).obj N) ≅ N where
  hom := (leftAdj D hG hL h).counit.app N
  inv := (rightAdj D hG hL).unit.app N
  hom_inv_id := counit_unit D hG hL h N
  inv_hom_id := by
    let := leftCounit_isIso D hG hL h N hN
    apply (cancel_epi ((leftAdj D hG hL h).counit.app N)).mp
    rw [← Category.assoc, counit_unit D hG hL h, Category.id_comp]
    exact (Category.comp_id ((leftAdj D hG hL h).counit.app N)).symm

include hL in
theorem nontrivial_res_iff_ind (h : D.IsProduct) (N : S k G) (hN : N.IsIrreducible) :
    Nontrivial ((res D hG).obj N) ↔ ∃ M : S k L, M.IsIrreducible ∧ Nonempty ((ind D hG).obj M ≅ N) := by
  constructor
  · intro hn
    exact ⟨_, res_irreducible D hG hL h N hN, ⟨recoveryIso D hG hL h N hN⟩⟩
  rintro ⟨M,hM,⟨e⟩⟩
  let := simple_nontrivial M hM
  let i : (res D hG).obj N ≅ M := (res D hG).mapIso e.symm ≪≫ (resIndIso D hG hL h).app M
  exact (SmoothRep.equivOfIso i).symm.injective.nontrivial

end Langlands.Parahoric.Coefficients
