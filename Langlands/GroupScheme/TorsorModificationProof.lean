import Langlands.GroupScheme.TorsorModification
import Langlands.GroupScheme.TorsorEtaleExcisionProof

/-! # Gluing framed torsors by étale excision -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.GroupScheme.FppfTorsor
namespace Modification

variable {S : Scheme.{u}} {G : GroupScheme S} {U D K : Over S}
    [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- A trivialization of the pullback of `P` to `U`. -/
abbrev Frame (P : FppfTorsor G) (U : Over S) :=
  (trivial G).pullback U.hom ⟶ P.pullback U.hom

variable (P : FppfTorsor G) (U : Over S)

/-- Evaluating a trivialization at the unit gives a section over `U`. -/
def frame : Frame P U ≃ (U ⟶ P.X) :=
  letI : Flat ((baseChange U.hom).obj G).X.hom := ((trivial G).pullback U.hom).flat
  letI : LocallyOfFinitePresentation ((baseChange U.hom).obj G).X.hom :=
    ((trivial G).pullback U.hom).lfp
  ((P.pullback U.hom).trivializationEquiv.trans
    (P.pullbackPointsEquiv U.hom (Over.mk (𝟙 U.left)))).trans
      (Iso.homCongr (Over.isoMk (Iso.refl U.left) (by simp)) (Iso.refl _))

/-- The unit section of the group over `U`. -/
def unitPt (G : GroupScheme S) (U : Over S) :
    Over.mk (𝟙 U.left) ⟶ ((baseChange U.hom).obj G).X := 1

theorem frame_left (a : Frame P U) : (frame P U a).left =
    (unitPt G U).left ≫ a.iso.hom.left ≫ Limits.pullback.fst P.X.hom U.hom := by
  change 𝟙 _ ≫ (((unitPt G U).left ≫ a.iso.hom.left) ≫ _) ≫ 𝟙 _ = _
  simp

theorem unitPt_fst (G : GroupScheme S) : (unitPt G U).left ≫
    Limits.pullback.fst G.X.hom U.hom = (1 : U ⟶ G.X).left := by
  have h := map_one (baseChangePointsEquiv U.hom G (Over.mk (𝟙 U.left)))
  let k : U ⟶ (Over.map U.hom).obj (Over.mk (𝟙 U.left)) := Over.homMk (𝟙 _) (by simp)
  have e := congrArg (k ≫ ·) h
  rw [MonObj.comp_one] at e
  have e' := congrArg CommaMorphism.left e
  change 𝟙 _ ≫ ((unitPt G U).left ≫ _) = _ at e'
  rw [Category.id_comp] at e'
  exact e'

theorem frame_map {Q : FppfTorsor G} (a : Frame P U) (f : P ⟶ Q) :
    frame Q U (a ≫ (pullbackFunctor G U.hom).map f) = frame P U a ≫ f.iso.hom := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, frame_left, frame_left]
  change (unitPt G U).left ≫ (a.iso.hom.left ≫ ((Over.pullback U.hom).map f.iso.hom).left) ≫
    Limits.pullback.fst Q.X.hom U.hom = _
  simp only [Category.assoc]
  rw [show ((Over.pullback U.hom).map f.iso.hom).left ≫ Limits.pullback.fst Q.X.hom U.hom =
    Limits.pullback.fst P.X.hom U.hom ≫ f.iso.hom.left from Limits.pullback.lift_fst _ _ _]

/-- Precomposition by right translation acts on the frame from the left. -/
theorem frame_comp (c : Frame (trivial G) U) (a : Frame P U) :
    frame P U (c ≫ a) = (show U ⟶ G.X from frame (trivial G) U c) • frame P U a := by
  let Z := Over.mk (𝟙 U.left)
  let k : U ⟶ (Over.map U.hom).obj Z := Over.homMk (𝟙 _) (by simp [Z])
  have aux (R : FppfTorsor G) (b : Frame R U) : frame R U b =
      k ≫ R.pullbackPointsEquiv U.hom Z (unitPt G U ≫ b.iso.hom) := by
    apply Over.OverMorphism.ext
    rw [frame_left, Over.comp_left, pullbackPointsEquiv_left, Over.comp_left]
    change _ = 𝟙 _ ≫ _
    rw [Category.id_comp, Category.assoc]
  let g : Z ⟶ ((baseChange U.hom).obj G).X := unitPt G U ≫ c.iso.hom
  have h : (unitPt G U ≫ c.iso.hom) = g • (show Z ⟶ ((trivial G).pullback U.hom).X from
      unitPt G U) := (mul_one g).symm
  rw [aux, aux, aux]
  change k ≫ P.pullbackPointsEquiv U.hom Z (unitPt G U ≫ c.iso.hom ≫ a.iso.hom) = _
  rw [← Category.assoc, h, a.equivariant, pullbackPointsEquiv_smul, ModObj.comp_smul, ← h]
  rfl

variable {U}

/-- Transport the reindexed trivialization along the two pullback comparisons. -/
def restrict (i : K ⟶ U) (a : Frame P U) : Frame P K :=
  (restrictComparison G i).inv.app (trivial G) ≫ (reindex G i).map a ≫
    (restrictComparison G i).hom.app P

private theorem unitPt_restrict (G : GroupScheme S) [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (i : K ⟶ U) :
    (unitPt G K).left ≫ ((restrictComparison G i).inv.app (trivial G)).iso.hom.left ≫
      projection G i ((trivial G).pullback U.hom) = i.left ≫ (unitPt G U).left := by
  let R := trivial G
  let e := R.pullbackComparison U.hom i.left K.hom (Over.w i)
  change (unitPt G K).left ≫ e.iso.inv.left ≫
    Limits.pullback.fst (R.pullback U.hom).X.hom i.left = _
  apply Limits.pullback.hom_ext (f := G.X.hom) (g := U.hom)
  · have hf : e.iso.inv.left ≫ Limits.pullback.fst (R.pullback U.hom).X.hom i.left ≫
        Limits.pullback.fst G.X.hom U.hom = Limits.pullback.fst G.X.hom K.hom :=
      R.pullbackComparison_inv_fst U.hom i.left K.hom (Over.w i)
    simp only [Category.assoc, hf, unitPt_fst]
    exact congrArg CommaMorphism.left (MonObj.comp_one (M := G.X) i).symm
  · have he : e.iso.inv.left ≫ Limits.pullback.snd (R.pullback U.hom).X.hom i.left =
        Limits.pullback.snd G.X.hom K.hom := Over.w e.iso.inv
    have hu (X : Over S) : (unitPt G X).left ≫ Limits.pullback.snd G.X.hom X.hom =
        𝟙 X.left := Over.w (unitPt G X)
    change (_ ≫ _ ≫ _) ≫ (R.pullback U.hom).X.hom = _
    rw [Category.assoc, Category.assoc, Limits.pullback.condition,
      ← Category.assoc e.iso.inv.left, he, ← Category.assoc, hu, Category.assoc i.left, hu]
    exact (Category.id_comp i.left).trans (Category.comp_id i.left).symm

theorem frame_restrict (i : K ⟶ U) (a : Frame P U) :
    frame P K (restrict P i a) = i ≫ frame P U a := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, frame_left, frame_left]
  change (unitPt G K).left ≫ (((restrictComparison G i).inv.app (trivial G)).iso.hom.left ≫
    ((reindex G i).map a).iso.hom.left ≫
    (P.pullbackComparison U.hom i.left K.hom (Over.w i)).iso.hom.left) ≫ _ = _
  have h : (P.pullbackComparison U.hom i.left K.hom (Over.w i)).iso.hom.left ≫
      Limits.pullback.fst P.X.hom K.hom = projection G i (P.pullback U.hom) ≫
      Limits.pullback.fst P.X.hom U.hom := P.pullbackComparison_hom_fst _ _ _ _
  rw [Category.assoc, Category.assoc, h, reindex_map_projection_assoc]
  simpa only [Category.assoc] using congrArg (· ≫ a.iso.hom.left ≫
    Limits.pullback.fst P.X.hom U.hom) (unitPt_restrict G i)

variable (i : K ⟶ U) (j : K ⟶ D) (g : K ⟶ G.X)

/-- The patch arrow goes from `U` to `D`, so it undoes the translation of
    the frame on `D`. -/
def patch : Patch G i j where
  P := (trivial G).pullback U.hom
  Q := (trivial G).pullback D.hom
  e := (restrictComparison G i).hom.app (trivial G) ≫
    inv ((frame (trivial G) K).symm g) ≫ (restrictComparison G j).inv.app (trivial G)

private theorem comm_iff (a : Frame P U) (b : Frame P D) :
    ((reindex G i).map a ≫ ((restrictPatch G i j).obj P).e =
      (patch i j g).e ≫ (reindex G j).map b) ↔
    j ≫ frame P D b = g • (i ≫ frame P U a) := by
  have h := frame_comp P K ((frame (trivial G) K).symm g) (restrict P i a)
  rw [Equiv.apply_symm_apply] at h
  rw [← frame_restrict, ← frame_restrict, ← h]
  rw [(frame P K).injective.eq_iff]
  unfold restrict
  change (_ ≫ ((restrictComparison G i).hom.app P ≫ (restrictComparison G j).inv.app P) =
    ((restrictComparison G i).hom.app (trivial G) ≫ inv ((frame (trivial G) K).symm g) ≫
      (restrictComparison G j).inv.app (trivial G)) ≫ _) ↔ _
  rw [← cancel_mono ((restrictComparison G j).hom.app P),
      ← cancel_epi ((restrictComparison G i).inv.app (trivial G)),
      ← cancel_epi ((frame (trivial G) K).symm g)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc,
    IsIso.hom_inv_id_assoc, Category.comp_id]
  exact eq_comm

/-- Effectivity of patches gives a torsor with the prescribed transition. -/
theorem exists_modification [(restrictPatch G i j).EssSurj] :
    ∃ R : FppfTorsor G, IsModification i j g R := by
  let F := restrictPatch G i j
  let A := patch i j g
  let R := F.objPreimage A
  let a : A ⟶ F.obj R := (F.objObjPreimageIso A).inv
  exact ⟨R, frame R U a.f, frame R D a.g, (comm_iff R i j g a.f a.g).mp a.comm⟩

/-- Full faithfulness suffices to compare torsors with specified frames. -/
theorem unique_hom [(restrictPatch G i j).Full] [(restrictPatch G i j).Faithful]
    (Q : FppfTorsor G) (s : U ⟶ P.X) (t : D ⟶ P.X) (s' : U ⟶ Q.X) (t' : D ⟶ Q.X)
    (h : j ≫ t = g • (i ≫ s)) (h' : j ≫ t' = g • (i ≫ s')) :
    ∃! e : Hom P Q, s ≫ e.iso.hom = s' ∧ t ≫ e.iso.hom = t' := by
  obtain ⟨a, rfl⟩ := (frame P U).surjective s
  obtain ⟨b, rfl⟩ := (frame P D).surjective t
  obtain ⟨a', rfl⟩ := (frame Q U).surjective s'
  obtain ⟨b', rfl⟩ := (frame Q D).surjective t'
  let F := restrictPatch G i j
  let v : patch i j g ⟶ F.obj P := ⟨a, b, (comm_iff P i j g a b).mpr h⟩
  let w : patch i j g ⟶ F.obj Q := ⟨a', b', (comm_iff Q i j g a' b').mpr h'⟩
  have test (e : P ⟶ Q) :
      (frame P U a ≫ e.iso.hom = frame Q U a' ∧ frame P D b ≫ e.iso.hom = frame Q D b') ↔
      v ≫ F.map e = w := by
    rw [← frame_map, ← frame_map, (frame Q U).injective.eq_iff, (frame Q D).injective.eq_iff]
    exact ⟨fun p => Patch.Hom.ext p.1 p.2, fun p =>
      ⟨congrArg Patch.Hom.f p, congrArg Patch.Hom.g p⟩⟩
  let e := F.preimage (inv v ≫ w)
  have he : v ≫ F.map e = w := by
    rw [show F.map e = _ from F.map_preimage _, IsIso.hom_inv_id_assoc]
  refine ⟨e, (test e).mpr he, fun f hf => ?_⟩
  apply F.map_injective
  exact (cancel_epi v).mp (((test f).mp hf).trans he.symm)

end Modification

variable {S : Scheme.{u}} {G : GroupScheme S} {U D K : Over S}
    {i : K ⟶ U} {j : K ⟶ D} {g : K ⟶ G.X} {P : FppfTorsor G}

/-- Multiplying the transition on the left changes the frame on `D`. -/
theorem IsModification.changeFrame (m : IsModification i j g P) (h : D ⟶ G.X) :
    IsModification i j ((j ≫ h) * g) P := by
  obtain ⟨s, t, ht⟩ := m
  exact ⟨s, h • t, by rw [ModObj.comp_smul, ht, mul_smul]⟩

/-- Pullback preserves the two frames and their transition. -/
theorem IsModification.pullback (m : IsModification i j g P) {T : Scheme.{u}} (b : T ⟶ S) :
    IsModification ((Over.pullback b).map i) ((Over.pullback b).map j)
      ((Over.pullback b).map g) (P.pullback b) := by
  obtain ⟨s, t, ht⟩ := m
  let F := Over.pullback b
  refine ⟨F.map s, F.map t, ?_⟩
  rw [← F.map_comp, ht, ← F.map_comp]
  change F.map (lift g (i ≫ s) ≫ γ[G.X, P.X]) =
    lift (F.map g) (F.map (i ≫ s)) ≫ Functor.LaxMonoidal.μ F G.X P.X ≫ F.map γ[G.X, P.X]
  rw [Functor.map_comp, ← Category.assoc, Functor.Monoidal.lift_μ]

open Modification in
/-- Gluing framed torsors along an elementary Nisnevich square. -/
theorem torsorModificationStatement : TorsorModificationStatement.{u} := by
  intro S G H incl _ _ _ _ U D K i j _ _ hK hD g
  have := etaleExcisionStatement G incl i j hK hD
  exact ⟨exists_modification i j g, fun P Q => unique_hom P i j g Q,
    fun _ m => ⟨m.changeFrame, fun _ b => m.pullback b⟩⟩

end Langlands.GroupScheme.FppfTorsor
