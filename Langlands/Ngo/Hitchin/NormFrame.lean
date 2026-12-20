import Langlands.Ngo.Hitchin.RegularNorm
import Langlands.Ngo.Hitchin.SplitCameralPairProof
import Langlands.Ngo.Hitchin.TwistedTorusChart
import Langlands.Ngo.Hitchin.CameralRepresentation

/-! # Change of frame for the regular cameral norm -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u v w d e f

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {a : Parameter X C A} {H : GroupScheme X.left}
  {Z : Scheme.{u}} (ν : Z ⟶ (splitCameralCover X P π a).left)
  {V U : Over (family X A).left} (hr : Set.range V.hom ⊆ (regularOpen X rs a : Set _))
  (l : V ⟶ Over.mk (ν ≫ (splitCameralCover X P π a).hom))

namespace RegularTorusFrame
open SplitCameralPairProof

/-- A lift to a scheme over the split cover gives both coordinates of a regular frame. -/
def ofLift : RegularTorusFrame rs π P ((Over.map a.left).obj V) where
  b := l.left ≫ ν ≫ SplitCameralPairProof.toral X P π a
  w := l.left ≫ ν ≫ frame X P π a
  toral := by
    have h : l.left ≫ ν ≫ (splitCameralCover X P π a).hom = V.hom := Over.w l
    change _ = V.hom ≫ a.left
    rw [← h]
    simp only [SplitCameralPairProof.toral, Category.assoc, (cameral_isPullback X π a).w]
    rfl
  regular := fun _ ⟨z, e⟩ => e ▸ hr ⟨z, rfl⟩
  outer := by
    have h : l.left ≫ ν ≫ (splitCameralCover X P π a).hom = V.hom := Over.w l
    change _ = (V.hom ≫ a.left) ≫ C.hom
    rw [Category.assoc V.hom, Over.w a, ← h]
    simp only [Category.assoc, (frame_square X P π a).w]
    rfl

theorem ofLift_restrict (f : U ⟶ V) (hu : Set.range U.hom ⊆ (regularOpen X rs a : Set _)) :
    ofLift ν hu (f ≫ l) = (ofLift ν hr l).restrict ((Over.map a.left).map f) := by
  simp only [ofLift, restrict, Over.map_map_left, Over.comp_left, Category.assoc]

variable {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}
  (F : DeckSections P H φ) (α : SchemeAction H T) (hπ : α.IsInvariant π)

theorem ofLift_move (l' : V ⟶ Over.mk (ν ≫ (splitCameralCover X P π a).hom))
    (g : SemidirectProduct W D φ)
    (he : l'.left ≫ ν = l.left ≫ ν ≫ (splitCameralAction X a π F α hπ g⁻¹).asIso.hom.left) :
    ofLift ν hr l' = (ofLift ν hr l).move F α hπ g := by
  let S := ofLift ν hr l
  have hw : l'.left ≫ ν ≫ frame X P π a = (S.outerPoint ≫ (F.deck g.right⁻¹).asIso.hom).left := by
    rw [← Category.assoc, he, Category.assoc, Category.assoc, act_frame, ← Category.assoc ν,
      ← Category.assoc]
    rfl
  have hb : l'.left ≫ ν ≫ SplitCameralPairProof.toral X P π a =
      (α.act (S.outerPoint ≫ F.coord g.left⁻¹) S.toralPoint).left := by
    obtain ⟨j, hj, ht, hact⟩ := act_toral X π F α hπ a g⁻¹
    let m := lift (S.outerPoint ≫ F.coord g.left⁻¹) S.toralPoint
    have hm : l.left ≫ ν ≫ j = m.left := by
      apply Limits.pullback.hom_ext
      · have h := congrArg Over.Hom.left (F.change g.right⁻¹ g.left⁻¹)
        rw [Category.assoc, Category.assoc, hj]
        rw [show m.left ≫ Limits.pullback.fst H.X.hom T.hom = (S.outerPoint ≫ F.coord g.left⁻¹).left
          from congrArg Over.Hom.left (lift_fst _ _)]
        rw [SemidirectProduct.inv_right, SemidirectProduct.inv_left, ← Over.comp_left, h]
        simp only [S, outerPoint, ofLift, Over.comp_left, Over.homMk_left, Category.assoc]
      · rw [Category.assoc, Category.assoc, ht]
        exact (congrArg Over.Hom.left (lift_snd (S.outerPoint ≫ F.coord g.left⁻¹) S.toralPoint)).symm
    rw [← Category.assoc, he, Category.assoc, Category.assoc, hact, ← Category.assoc ν,
      ← Category.assoc, hm]
    rfl
  simp only [S, ofLift, move, RegularTorusFrame.mk.injEq] at hb hw ⊢
  exact ⟨hb, hw⟩

end RegularTorusFrame

variable {D : Type w} [Group D] {L : Type d} {M : Type u} [AddCommGroup M]
  {N : Type e} [AddCommGroup N] {R : RootDatum L M N} (δ : D →* R.Aut)

theorem cameralRepresentation_dual (q : SemidirectProduct R.weylGroup D (weylAction δ))
    (χ : M) (n : N) :
    R.toPerfPair χ (cameralRepresentation δ q n) =
      R.toPerfPair ((weylLift δ q⁻¹).weightEquiv χ) n := by
  have h := cameralRepresentation_pair δ q⁻¹ χ (cameralRepresentation δ q n)
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h
  exact h.symm

namespace UnitRestriction
open RegularTorusFrame

variable {G : Type v} [Group G] [Fintype G] {I : Type f} [Fintype I]
  {J K : CommGroupScheme (family X A).left} {J₀ : CommGroupScheme C.left}
  (F : DeckSections P H (weylAction δ)) (α : SchemeAction H T) (hπ : α.IsInvariant π)
  (iG : G →* SemidirectProduct R.weylGroup D (weylAction δ))
  (σ : G →* Aut (Over.mk (ν ≫ (splitCameralCover X P π a).hom)))
  (hσ : ∀ g, (σ g).asIso.hom.left ≫ ν =
    ν ≫ (splitCameralAction X a π F α hπ (iG g)).asIso.hom.left)
  (E : UnitRestriction (ν ≫ (splitCameralCover X P π a).hom) J)
  (U₀ : PowerCoordinates J K I) (b : Module.Basis I ℤ N)
  (T₀ : RegularTorusChart rs π P J₀ M) (hT : T₀.RespectsDeck δ F α hπ)

include hσ hT in
/-- The lift changes both the product and the torus frame by the same character action. -/
theorem normAt_move (g : G) (y : V ⟶ K.X) :
    E.normAt σ U₀ b R ((cameralRepresentation δ).comp iG) T₀
      (ofLift ν hr (l ≫ (σ g).asIso.hom)) (l ≫ (σ g).asIso.hom) y =
    E.normAt σ U₀ b R ((cameralRepresentation δ).comp iG) T₀ (ofLift ν hr l) l y := by
  have hm := ofLift_move ν hr l F α hπ (l ≫ (σ g).asIso.hom) (iG g)⁻¹ (by
    rw [inv_inv, Over.comp_left, Category.assoc, hσ])
  apply (T₀.chart X a V (ofLift ν hr (l ≫ (σ g).asIso.hom))).injective
  apply MonoidHom.ext
  intro χ
  rw [normAt_chart]
  refine (E.deckNorm_move σ (V := V) (l := l.left) (Over.w l) U₀ b R
    ((cameralRepresentation δ).comp iG) g y χ.toAdd ((weylLift δ (iG g)⁻¹).weightEquiv χ.toAdd)
    (cameralRepresentation_dual δ (iG g) χ.toAdd)).trans ?_
  rw [← E.normAt_chart σ U₀ b R ((cameralRepresentation δ).comp iG) T₀ (ofLift ν hr l) l y, hm]
  exact (hT (ofLift ν hr l) (iG g)⁻¹ (baseChangePointsEquiv a.left J₀.toGrp V
    (E.normAt σ U₀ b R ((cameralRepresentation δ).comp iG) T₀ (ofLift ν hr l) l y)) χ.toAdd).symm

end UnitRestriction
end Langlands.Ngo.Hitchin
