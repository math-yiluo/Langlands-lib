import Langlands.Geometry.EtaleFrobeniusBetweenPoints
import Langlands.Shimura.Coefficients.EtaleFrameEvaluationBaseChange
import Langlands.Shimura.Coefficients.EtalePointFrameLifts

/-! # Evaluation of a refined coefficient transport at a point -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open Langlands.Geometry EtaleDerivedSections EtaleInverseImage
open EtaleFrobeniusCorrespondenceLefschetz

open private modelPointSectionsIso_hom_app from Langlands.Geometry.EtaleModelPointSections
open private modelPointSectionsIso_inv_app_comp from Langlands.Geometry.EtaleFrobeniusBetweenPoints

universe u

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

variable {R : Type u} [CommRing R] {G : Type u} [Group G]
variable {X C T Z : Scheme.{u}}

local notation "I[" f "]" => inverseImage f R
local notation "Mod" => ModuleCat.{u} R
local notation "Const" S:max => constantSheaf (Scheme.smallEtaleTopology S) Mod
local notation "Top" S:max => (⊤_ Scheme.Etale S)
local notation "htop" => terminalIsTerminal

variable (Y : Action X.Etale G) (M : Action Mod G)

local notation "F" => (etaleAssociatedFunctor X Y).obj M

/-- Evaluate the inverse image of an associated sheaf in the frame
given by a scheme lift to the covering scheme. -/
def inverseImageAssociatedLiftEvaluation (f : T ⟶ X) (l : T ⟶ Y.V.left)
    (hl : l ≫ Y.V.hom = f) : I[f].obj F ⟶ (Const T).obj M.V :=
  inverseImageAssociatedFrameEvaluation f Y M htop (etalePointFrameOfLift f Y.V l hl)

local notation "ε[" f "," l "," h "]" => inverseImageAssociatedLiftEvaluation Y M f l h

/-- In the frame from a scheme lift, the evaluation on an étale chart is
the evaluation on its composite chart in the original site. -/
theorem inverseImageAssociatedFrameEvaluation_ofLift_etale
    (f : T ⟶ X) [Etale f] (l : T ⟶ Y.V.left) (hl : l ≫ Y.V.hom = f)
    (V : T.Etale) :
    (ε[f,l,hl]).hom.app (op V) =
      ((inverseImageIsoRestriction f R).hom.app F).hom.app (op V) ≫
        etaleAssociatedSectionEvaluation Y M ((EtalePullback.siteMap f).obj V)
          (MorphismProperty.Over.homMk (V.hom ≫ l) (by
            change (V.hom ≫ l) ≫ Y.V.hom = V.hom ≫ f
            rw [Category.assoc, hl])) ≫
        ((EtalePullback.constantPullbackIso f Mod).hom.app M.V).hom.app (op V) := by
  rw [inverseImageAssociatedLiftEvaluation, inverseImageAssociatedFrameEvaluation_hom_app,
    inverseImageAssociatedSectionEvaluation_etale]
  congr 2
  apply congrArg (etaleAssociatedSectionEvaluation Y M ((EtalePullback.siteMap f).obj V))
  apply MorphismProperty.Over.Hom.ext
  change ((terminal.from V).left ≫ (etalePointFrameOfLift f Y.V l hl).left) ≫
      pullback.fst Y.V.hom f =
    V.hom ≫ l
  have hw : (terminal.from V).left ≫ (Top T).hom = V.hom := (terminal.from V).w
  rw [Category.assoc, etalePointFrameOfLift_fst, ← Category.assoc, hw]

private theorem inverseImageAssociatedFrameEvaluation_ofLift_pullback
    (f : T ⟶ X) (s : Z ⟶ T) (l : T ⟶ Y.V.left) (hl : l ≫ Y.V.hom = f) :
    I[s].map (ε[f,l,hl]) ≫ (inverseImageConstantIso s R).hom.app M.V =
      (inverseImageComp R f s).hom.app F ≫
        ε[s ≫ f,s ≫ l,by rw [Category.assoc, hl]] := by
  let t := (etaleObjectPullback s).obj (Top T)
  let ht : IsTerminal t := (htop : IsTerminal (Top T)).isTerminalObj (etaleObjectPullback s)
  let j : Top Z ⟶ t := ht.from (Top Z)
  let e := (etaleObjectPullbackComp f s).app Y.V
  let b := etalePointFrameOfLift f Y.V l hl
  let b' := (etaleObjectPullback s).map b ≫ e.inv
  have hb : b' ≫ e.hom = (etaleObjectPullback s).map b := by simp [b']
  unfold inverseImageAssociatedLiftEvaluation
  rw [inverseImageAssociatedFrameEvaluation_comp f s Y M htop ht b b' hb]
  have hframe : j ≫ b' = etalePointFrameOfLift (s ≫ f) Y.V (s ≫ l)
      (by rw [Category.assoc, hl]) := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · have hfst : e.hom.left ≫ pullback.fst (pullback.snd Y.V.hom f) s ≫
          pullback.fst Y.V.hom f = pullback.fst Y.V.hom (s ≫ f) :=
        etaleObjectPullbackComp_hom_fst_fst f s Y.V
      have hmap : ((etaleObjectPullback s).map b).left ≫
          pullback.fst (pullback.snd Y.V.hom f) s = pullback.fst (Top T).hom s ≫ b.left :=
        etaleObjectPullback_map_fst s b
      have hb₁ : b.left ≫ pullback.fst Y.V.hom f = (Top T).hom ≫ l :=
        etalePointFrameOfLift_fst f Y.V l hl
      have hj : j.left ≫ pullback.snd (Top T).hom s = (Top Z).hom := j.w
      rw [show (j ≫ b').left ≫ pullback.fst Y.V.hom (s ≫ f) =
          (j ≫ (b' ≫ e.hom)).left ≫
            pullback.fst (pullback.snd Y.V.hom f) s ≫ pullback.fst Y.V.hom f by
        change (j.left ≫ b'.left) ≫ pullback.fst Y.V.hom (s ≫ f) =
          (j.left ≫ b'.left ≫ e.hom.left) ≫
            pullback.fst (pullback.snd Y.V.hom f) s ≫ pullback.fst Y.V.hom f
        simp only [Category.assoc, hfst], hb]
      change (j.left ≫ ((etaleObjectPullback s).map b).left) ≫
          pullback.fst (pullback.snd Y.V.hom f) s ≫ pullback.fst Y.V.hom f = _
      simp only [Category.assoc, reassoc_of% hmap, hb₁, etalePointFrameOfLift_fst,
        pullback.condition_assoc, reassoc_of% hj]
    · exact (j ≫ b').w.trans (etalePointFrameOfLift (s ≫ f) Y.V (s ≫ l)
        (by rw [Category.assoc, hl])).w.symm
  congr 1
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun V => ?_)
  rw [inverseImageAssociatedFrameEvaluation_hom_app (s ≫ f) Y M ht b',
    inverseImageAssociatedFrameEvaluation_hom_app (s ≫ f) Y M htop]
  have hV : ht.from V.unop = terminal.from V.unop ≫ j :=
    ht.hom_ext _ _
  rw [hV, Category.assoc, hframe]
  congr 2

private theorem inverseImageAssociatedFrameEvaluation_ofLift_congr
    {f f' : Z ⟶ X} (h : f = f') (l : Z ⟶ Y.V.left)
    (hl : l ≫ Y.V.hom = f) (hl' : l ≫ Y.V.hom = f') :
    (inverseImageCongr R h).hom.app F ≫ ε[f',l,hl'] = ε[f,l,hl] := by
  subst f'
  rw [inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]

private theorem finerFrameEvaluation
    (f : C ⟶ X) (d : T ⟶ C) (s : Z ⟶ T) (l : T ⟶ Y.V.left)
    (hl : l ≫ Y.V.hom = d ≫ f) :
    I[s].map ((inverseImageComp R f d).hom.app F ≫ ε[d ≫ f,l,hl]) ≫
        (inverseImageConstantIso s R).hom.app M.V =
      (inverseImageComp R d s).hom.app (I[f].obj F) ≫
        (inverseImageComp R f (s ≫ d)).hom.app F ≫
          ε[(s ≫ d) ≫ f,s ≫ l,by rw [Category.assoc, hl, Category.assoc]] := by
  have ha := congrArg (fun t => t.app F) (inverseImageComp_assoc R f d s)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.id_comp, Category.assoc] at ha
  rw [Functor.map_comp, Category.assoc, inverseImageAssociatedFrameEvaluation_ofLift_pullback,
    ← Category.assoc, ha]
  simp only [Category.assoc]
  rw [inverseImageAssociatedFrameEvaluation_ofLift_congr Y M (Category.assoc s d f)
    (s ≫ l) (by rw [Category.assoc, hl, Category.assoc]) (by rw [Category.assoc, hl])]

variable {a b : C ⟶ X} (d : T ⟶ C) (s : Z ⟶ T)
variable (lₐ lᵦ : T ⟶ Y.V.left)
variable (hₐ : lₐ ≫ Y.V.hom = d ≫ a) (hᵦ : lᵦ ≫ Y.V.hom = d ≫ b)

local notation "q" => s ≫ d
local notation "leftEval" => ε[q ≫ a,s ≫ lₐ,by rw [Category.assoc, hₐ, Category.assoc]]
local notation "rightEval" => ε[q ≫ b,s ≫ lᵦ,by rw [Category.assoc, hᵦ, Category.assoc]]

private theorem refinedFrameTransport
    (v : I[b].obj F ⟶ I[a].obj F) (m : M.V ⟶ M.V)
    (hv : I[d].map v ≫ (inverseImageComp R a d).hom.app F ≫ ε[d ≫ a,lₐ,hₐ] =
      (inverseImageComp R b d).hom.app F ≫ ε[d ≫ b,lᵦ,hᵦ] ≫ (Const T).map m) :
    (inverseImageComp R b q).inv.app F ≫ I[q].map v ≫
        (inverseImageComp R a q).hom.app F ≫ leftEval =
      rightEval ≫ (Const Z).map m := by
  have h := congrArg (fun t => I[s].map t ≫ (inverseImageConstantIso s R).hom.app M.V) hv
  have hconst := (inverseImageConstantIso s R).hom.naturality m
  change I[s].map ((Const T).map m) ≫ (inverseImageConstantIso s R).hom.app M.V =
    (inverseImageConstantIso s R).hom.app M.V ≫ (Const Z).map m at hconst
  have hr :
      I[s].map ((inverseImageComp R b d).hom.app F ≫ ε[d ≫ b,lᵦ,hᵦ] ≫ (Const T).map m) ≫
        (inverseImageConstantIso s R).hom.app M.V =
      (inverseImageComp R d s).hom.app (I[b].obj F) ≫
        (inverseImageComp R b q).hom.app F ≫ rightEval ≫ (Const Z).map m := by
    rw [← Category.assoc, Functor.map_comp, Category.assoc, hconst, ← Category.assoc,
      finerFrameEvaluation]
    simp only [Category.assoc]
  rw [hr, Functor.map_comp, Category.assoc, finerFrameEvaluation] at h
  have hn := (inverseImageComp R d s).hom.naturality v
  change I[s].map (I[d].map v) ≫ (inverseImageComp R d s).hom.app (I[a].obj F) =
    (inverseImageComp R d s).hom.app (I[b].obj F) ≫ I[q].map v at hn
  simp only [reassoc_of% hn] at h
  apply (cancel_epi ((inverseImageComp R b q).hom.app F)).mp
  rw [Iso.hom_inv_id_app_assoc]
  exact (cancel_epi ((inverseImageComp R d s).hom.app (I[b].obj F))).mp h

section Point

variable {D : ℕᵒᵖ ⥤ GrpCat.{u}} (Yₛ : EquivariantDiagram D X.Etale)
  (hY : ∀ i, IsFiniteGeometricTorsor X (Yₛ.action i))
  (Mₛ : EquivariantDiagram D Mod) (sₚ : Z ⟶ T)

local notation "S" => etaleAssociatedVaryingSystem X Yₛ hY Mₛ
local notation "Q" => sections Z R

variable (v : S ⋙ I[b] ⟶ S ⋙ I[a]) (i : ℕᵒᵖ)
variable (l₁ l₂ : T ⟶ (Yₛ.action i).V.left)
variable (h₁ : l₁ ≫ (Yₛ.action i).V.hom = d ≫ a)
variable (h₂ : l₂ ≫ (Yₛ.action i).V.hom = d ≫ b)

local notation "U" => Yₛ.action i
local notation "N" => Mₛ.action i
local notation "qₚ" => sₚ ≫ d
local notation "E[" f "," l "," h "]" =>
  inverseImageAssociatedLiftEvaluation (U) (N) f l h

/-- A coefficient map expressed in two frames on a common refinement
acts on the sections at a lifted point by the same module map. -/
theorem correspondencePointSectionsMap_refinedEvaluation_app
    (m : Mₛ.obj.obj i ⟶ Mₛ.obj.obj i)
    (hv : I[d].map (v.app i) ≫ (inverseImageComp R a d).hom.app ((S).obj i) ≫
          E[d ≫ a,l₁,h₁] =
      (inverseImageComp R b d).hom.app ((S).obj i) ≫ E[d ≫ b,l₂,h₂] ≫ (Const T).map m) :
    (correspondencePointSectionsMap v qₚ).app i ≫
        inverseImageAssociatedGlobalEvaluation (U) (N) (qₚ ≫ a)
          (etalePointFrameOfLift (qₚ ≫ a) (U).V (sₚ ≫ l₁)
            (by rw [Category.assoc, h₁, Category.assoc])) =
      inverseImageAssociatedGlobalEvaluation (U) (N) (qₚ ≫ b)
          (etalePointFrameOfLift (qₚ ≫ b) (U).V (sₚ ≫ l₂)
            (by rw [Category.assoc, h₂, Category.assoc])) ≫
        ((Const Z).map m).hom.app (op (Top Z)) := by
  let B₁ := etalePointFrameOfLift (qₚ ≫ a) (U).V (sₚ ≫ l₁)
    (by rw [Category.assoc, h₁, Category.assoc])
  let B₂ := etalePointFrameOfLift (qₚ ≫ b) (U).V (sₚ ≫ l₂)
    (by rw [Category.assoc, h₂, Category.assoc])
  let Fᵢ := (etaleAssociatedFunctor X (U)).obj (N)
  let u : I[b].obj Fᵢ ⟶ I[a].obj Fᵢ := v.app i
  let e₁ := inverseImageAssociatedFrameEvaluation (qₚ ≫ a) (U) (N) htop B₁
  let e₂ := inverseImageAssociatedFrameEvaluation (qₚ ≫ b) (U) (N) htop B₂
  have h := refinedFrameTransport (U) (N) d sₚ l₁ l₂ h₁ h₂ (v.app i) m hv
  have hₛ := congrArg (fun k => (Q).map k ≫
    (sectionsIso Z R).hom.app ((Const Z).obj (Mₛ.obj.obj i))) h
  simp only [Functor.map_comp, Category.assoc] at hₛ
  have he (f : Z ⟶ X) (B : Top Z ⟶ ((etaleTorsorPullbackFunctor f (D.obj i)).obj (U)).V) :
      (Q).map (inverseImageAssociatedFrameEvaluation f (U) (N) htop B) ≫
          (sectionsIso Z R).hom.app ((Const Z).obj (N).V) =
        inverseImageAssociatedGlobalEvaluation (U) (N) f B := by
    rw [(sectionsIso Z R).hom.naturality
      (inverseImageAssociatedFrameEvaluation f (U) (N) htop B)]
    unfold inverseImageAssociatedGlobalEvaluation
    change (sectionsIso Z R).hom.app _ ≫
      (inverseImageAssociatedFrameEvaluation f (U) (N) htop B).hom.app (op (Top Z)) = _
    rw [inverseImageAssociatedFrameEvaluation_hom_app]
    congr 2
    have ht : (terminalIsTerminal : IsTerminal (Top Z)).from (Top Z) = 𝟙 _ :=
      terminalIsTerminal.hom_ext _ _
    rw [ht, Category.id_comp]
  have hnat := (sectionsIso Z R).hom.naturality ((Const Z).map m)
  change (Q).map ((Const Z).map m) ≫ (sectionsIso Z R).hom.app _ =
    (sectionsIso Z R).hom.app _ ≫ ((Const Z).map m).hom.app (op (Top Z)) at hnat
  rw [hnat] at hₛ
  change (Q).map ((inverseImageComp R b qₚ).inv.app Fᵢ) ≫ (Q).map (I[qₚ].map u) ≫
      (Q).map ((inverseImageComp R a qₚ).hom.app Fᵢ) ≫
        (Q).map e₁ ≫ (sectionsIso Z R).hom.app ((Const Z).obj (N).V) =
    (Q).map e₂ ≫ (sectionsIso Z R).hom.app ((Const Z).obj (N).V) ≫
      ((Const Z).map m).hom.app (op (Top Z)) at hₛ
  rw [he (qₚ ≫ a) B₁, reassoc_of% (he (qₚ ≫ b) B₂)] at hₛ
  unfold correspondencePointSectionsMap
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, modelPointSectionsIso_inv_app_comp,
    modelPointSectionsIso_hom_app, Category.assoc]
  rw [projectionInverseImageIso, Iso.trans_hom, NatTrans.comp_app,
    inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]
  exact hₛ

end Point

end Langlands.Shimura.Coefficients
