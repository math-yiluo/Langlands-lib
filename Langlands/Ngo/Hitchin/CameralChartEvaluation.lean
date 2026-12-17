import Langlands.Ngo.Hitchin.SplitCameralDescent
import Langlands.Ngo.Hitchin.DualNumberJet
import Langlands.Ngo.Hitchin.PointEvaluationProof
import Langlands.Ngo.Hitchin.CameralSplitSmooth

/-! # Evaluation and interpolation in split coordinates -/

noncomputable section
universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme
open Langlands.AlgebraicGeometry.AlgebraicSpace
namespace Langlands.Ngo.Hitchin.Wall

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
local notation "K" => Spec (CommRingCat.of k)
local notation "Δ" => Spec (CommRingCat.of (DualNumber k))

section General
variable {C : Over X.left} {B T : Over (Spec (.of k))} {Z : Over X.left}

private def changeBase (B : Over K) (Z : Over X.left) :
    pullback B.hom (Z.hom ≫ X.hom) ⟶ (family X B).left :=
  pullback.map B.hom (Z.hom ≫ X.hom) B.hom X.hom (𝟙 _) Z.hom (𝟙 _) (by simp) (by simp)

private def lifted (Z : Over X.left) (a : Parameter X C B) :
    pullback B.hom (Z.hom ≫ X.hom) ⟶ pullback C.hom Z.hom :=
  pullback.lift (changeBase X B Z ≫ a.left) (pullback.snd B.hom (Z.hom ≫ X.hom)) (by
    rw [Category.assoc, Over.w a]
    exact pullback.lift_snd _ _ _)

private lemma fiber_iso (l : (Over.pullback Z.hom).obj C ≅
    (Over.pullback (Z.hom ≫ X.hom)).obj T) (a : Parameter X C B)
    (x : K ⟶ Z.left) (hx : x ≫ Z.hom ≫ X.hom = 𝟙 _) :
    ∃ i : pullback C.hom (x ≫ Z.hom) ⟶ T.left, IsIso i ∧
      mark B.hom x hx ≫ lifted X Z a ≫ l.hom.left ≫ pullback.fst _ _ =
        pointEvaluation X (x ≫ Z.hom) (by rw [Category.assoc, hx]) a ≫ i := by
  let d := pullback.lift (pullback.fst C.hom (x ≫ Z.hom))
    (pullback.snd C.hom (x ≫ Z.hom) ≫ x) (f := C.hom) (g := Z.hom)
    (by rw [pullback.condition, Category.assoc])
  have hd : IsPullback d (pullback.snd C.hom (x ≫ Z.hom)) (pullback.snd C.hom Z.hom) x := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback C.hom Z.hom)
    rw [show d ≫ pullback.fst C.hom Z.hom = _ from pullback.lift_fst _ _ _]
    exact IsPullback.of_hasPullback _ _
  have hl : IsPullback l.hom.left (pullback.snd C.hom Z.hom)
      (pullback.snd T.hom (Z.hom ≫ X.hom)) (𝟙 _) := by
    apply IsPullback.of_horiz_isIso
    exact ⟨(Over.w l.hom).trans (Category.comp_id _).symm⟩
  have hi := hd.paste_horiz (hl.paste_horiz (IsPullback.of_hasPullback T.hom (Z.hom ≫ X.hom)))
  rw [Category.id_comp, hx] at hi
  refine ⟨_, hi.isIso_fst_of_isIso, ?_⟩
  have hm : mark B.hom x hx ≫ changeBase X B Z =
      Hitchin.mark X (constantMark X (x ≫ Z.hom) (by rw [Category.assoc, hx]) B) := by
    apply pullback.hom_ext
    · simp [changeBase, pullback.map, Hitchin.mark]
    · simp [changeBase, pullback.map, Hitchin.mark, constantMark]
  rw [← Category.assoc, ← Category.assoc (pointEvaluation _ _ _ _)]
  apply congrArg (· ≫ l.hom.left ≫ pullback.fst _ _)
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, show lifted X Z a ≫ pullback.fst _ _ = _ from
        pullback.lift_fst _ _ _, show d ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _,
      pointEvaluation_fst, ← Category.assoc, hm]
  · simp [lifted, d]

/-- A section determines a rational parameter. Evaluating there on any
test with constant parameter recovers the section. -/
private lemma constant_section (e : (schemeYoneda K).obj B ≅ base X C)
    (s : Over.mk (𝟙 X.left) ⟶ C) :
    ∃ a : K ⟶ B.left, a ≫ B.hom = 𝟙 _ ∧
      ∀ (Y : Scheme.{u}) (y : Y ⟶ (family X B).left) (m : Y ⟶ K),
        y ≫ projection X B = m ≫ a → y ≫ (evaluation X e).left = y ≫ (family X B).hom ≫ s.left := by
  let O := Over.mk (𝟙 K)
  let t : Parameter X C O := Over.homMk ((family X O).hom ≫ s.left)
    (by rw [Category.assoc, Over.w s]; exact Category.comp_id _)
  let a := classify X e t
  refine ⟨a.left, Over.w a, ?_⟩
  intro Y y m hy
  let i := pullback.lift m (y ≫ (family X B).hom) (f := O.hom) (g := X.hom) (by
    change m ≫ 𝟙 _ = (y ≫ pullback.snd B.hom X.hom) ≫ X.hom
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    change _ = (y ≫ projection X B) ≫ _
    rw [hy, Category.assoc, Over.w a]
    rfl)
  let g := (Over.pullback X.hom).map a
  have hi : i ≫ g.left = y := by
    apply pullback.hom_ext
    · change (i ≫ g.left) ≫ projection X B = _
      rw [Category.assoc, (family_isPullback X a).w]
      exact (pullback.lift_fst_assoc _ _ _ _).trans hy.symm
    · rw [Category.assoc, show g.left ≫ pullback.snd B.hom X.hom = _ from Over.w g]
      exact pullback.lift_snd _ _ _
  have he : g.left ≫ (evaluation X e).left = (family X O).hom ≫ s.left :=
    congrArg (fun f => f.left) (evaluation_classify X e t)
  calc
    _ = (i ≫ g.left) ≫ (evaluation X e).left := by rw [hi]
    _ = _ := by
      rw [Category.assoc, he, ← Category.assoc]
      exact congrArg (· ≫ s.left) (pullback.lift_snd _ _ _)

variable [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]

private lemma fixed_smooth (D : LineBundle X.left)
    (hD : 2 * (Curve.genus X : ℤ) < Curve.degree X D) (hC : HasSplitPresentation D C)
    (e : (schemeYoneda K).obj B ≅ base X C)
    (l : (Over.pullback Z.hom).obj C ≅ (Over.pullback (Z.hom ≫ X.hom)).obj T)
    (x : K ⟶ Z.left) (hx : x ≫ Z.hom ≫ X.hom = 𝟙 _) :
    let f := mark B.hom x hx ≫ lifted X Z (evaluation X e) ≫ l.hom.left ≫ pullback.fst _ _
    Smooth f ∧ GeometricallyIrreducible f := by
  obtain ⟨i, hi, hf⟩ := fiber_iso X l (evaluation X e) x hx
  obtain ⟨hs, _, hg⟩ := pointEvaluation_proof k X D hD C hC B e (x ≫ Z.hom)
    (by rw [Category.assoc, hx])
  dsimp only
  rw [hf, MorphismProperty.cancel_right_of_respectsIso (P := @Smooth),
    MorphismProperty.cancel_right_of_respectsIso (P := @GeometricallyIrreducible)]
  exact ⟨hs, hg⟩

/-- Transport a prescribed dual-number point back through the trivialization,
then interpolate the resulting jet by a global section. -/
private lemma prescribe (D : LineBundle X.left)
    (hD : 2 * (Curve.genus X : ℤ) < Curve.degree X D) (hC : HasSplitPresentation D C)
    (e : (schemeYoneda K).obj B ≅ base X C) [Etale Z.hom]
    (l : (Over.pullback Z.hom).obj C ≅ (Over.pullback (Z.hom ≫ X.hom)).obj T)
    (x : K ⟶ Z.left) (hx : x ≫ Z.hom ≫ X.hom = 𝟙 _)
    (c : Δ ⟶ T.left) (hc : c ≫ T.hom = dualNumberProjection k) :
    ∃ (a : K ⟶ B.left) (i : Δ ⟶ pullback B.hom (Z.hom ≫ X.hom)),
      dualNumberAugmentation k ≫ i = a ≫ mark B.hom x hx ∧
      i ≫ pullback.fst _ _ = dualNumberProjection k ≫ a ∧
      i ≫ lifted X Z (evaluation X e) ≫ l.hom.left ≫ pullback.fst _ _ = c := by
  obtain ⟨j, hj, hjp, hjc⟩ := exists_dualNumber_jet X.hom Z.hom x hx
  let d := pullback.lift c j (f := T.hom) (g := Z.hom ≫ X.hom) (hc.trans hjp.symm)
  let r := d ≫ l.inv.left
  have hr : r ≫ pullback.snd C.hom Z.hom = j := by
    unfold r
    rw [Category.assoc, show l.inv.left ≫ pullback.snd C.hom Z.hom = _ from Over.w l.inv]
    exact pullback.lift_snd _ _ _
  let y : Over.mk (j ≫ Z.hom) ⟶ C := Over.homMk (r ≫ pullback.fst C.hom Z.hom) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hr]
    rfl)
  have := finite_dualNumber k
  obtain ⟨s, hs⟩ := firstJet k X D hD C hC (DualNumber k) (finrank_dualNumber k).le
    (j ≫ Z.hom) (by rw [Category.assoc, hjp]) y
  have hjs : (j ≫ Z.hom) ≫ s.left = r ≫ pullback.fst C.hom Z.hom :=
    congrArg (fun f => f.left) hs
  obtain ⟨a, ha, he⟩ := constant_section X e s
  let i := pullback.lift (dualNumberProjection k ≫ a) j (f := B.hom) (g := Z.hom ≫ X.hom)
    (by rw [Category.assoc, ha, Category.comp_id]; exact hjp.symm)
  have hi : i ≫ lifted X Z (evaluation X e) = r := by
    apply pullback.hom_ext
    · have hb : (i ≫ changeBase X B Z) ≫ projection X B = dualNumberProjection k ≫ a := by
        simp [changeBase, projection, pullback.map, i]
      have hu : (i ≫ changeBase X B Z) ≫ (family X B).hom = j ≫ Z.hom := by
        change _ ≫ pullback.snd B.hom X.hom = _
        simp [changeBase, pullback.map, i]
      unfold lifted
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, he _ _ _ hb,
        ← Category.assoc, hu, hjs]
    · rw [hr]
      simp [lifted, i]
  refine ⟨a, i, ?_, pullback.lift_fst _ _ _, ?_⟩
  · have hδ : dualNumberAugmentation k ≫ dualNumberProjection k = 𝟙 _ := by
      unfold dualNumberAugmentation dualNumberProjection
      rw [← Spec.map_comp, ← Spec.map_id]
      rfl
    apply pullback.hom_ext
    · simp only [i, Category.assoc, mark_fst, Category.comp_id, pullback.lift_fst]
      rw [← Category.assoc, hδ, Category.id_comp]
    · rw [Category.assoc, Category.assoc, mark_snd, ← Category.assoc a, ha, Category.id_comp]
      unfold i
      rw [pullback.lift_snd]
      exact hj
  · rw [← Category.assoc, hi]
    have h : l.inv.left ≫ l.hom.left = 𝟙 _ := congrArg (fun f => f.left) l.inv_hom_id
    unfold r
    rw [Category.assoc, ← Category.assoc l.inv.left, h, Category.id_comp]
    exact pullback.lift_fst _ _ _

end General

/-- Interpolation and fixed-point evaluation in the split charts give
smoothness above every generic parameter. -/
theorem generic_smooth [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom]
    [IsProper X.hom] [GeometricallyConnected X.hom]
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {I : Type w} [Finite I] {N : Type z} [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] {P : RootDatum I M N} [P.IsReduced] (b : P.Base)
    (h : GoodCharacteristic k b) {Θ : Type v} [Group Θ]
    {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* P.Aut}
    {A : ToralTwist X.hom ρ act} {δ : ToralDilation k P} (E : A.Dilation δ)
    (D : LineBundle X.left) (hD : 2 * (Curve.genus X : ℤ) < Curve.degree X D)
    (hC : HasSplitPresentation D (E.twistedBase D))
    [IsFinite (E.twistedCover D).left] (B : Over K) [IsLocallyNoetherian B.left] [Smooth B.hom]
    (e : (schemeYoneda K).obj B ≅ base X (E.twistedBase D))
    (t : B.left) (ht : t ∈ genericPoints B.left) :
    t ∈ smoothCameralOpen X (E.twistedCover D) (evaluation X e) := by
  have := (weylOrderUnit k I M N P b h).1
  have := (toralCoverFinite k M I N P).2
  have := cover_presentation b h
  apply mem_smoothCameralOpen_of_split X E D (evaluation X e) t
  intro Z _ l s q y hy
  have : SmoothOfRelativeDimension 1 (Z.hom ≫ X.hom) :=
    smoothOfRelativeDimension_comp 0 1 Z.hom X.hom
  refine smooth_split b h (splitEvaluation X E D (evaluation X e) l s) ?_ ?_ ?_ y ?_
  · rw [splitEvaluation_over, pullback.condition]
  · exact fixed_smooth X D hD hC e (E.baseIso l s)
  · intro x hx c
    exact prescribe X D hD hC e (E.baseIso l s) x hx (sp c) (sp_base c)
  · change q y ∈ genericPoints B.left
    rwa [hy]

end Langlands.Ngo.Hitchin.Wall
