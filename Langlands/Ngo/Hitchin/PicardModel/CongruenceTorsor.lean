import Langlands.Ngo.Hitchin.PicardModel.CongruenceCurve
import Langlands.GroupScheme.TorsorInverse
import Langlands.GroupScheme.TorsorTwistDescent

/-! # Comparing reductions with the same frame on a congruence mark -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin.CongruenceLift
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {S Z : Scheme.{u}} {z : Z ⟶ S} {U T : Over S}
    {G H : GroupScheme S} {φ : G ⟶ H} {P R : FppfTorsor G} {Q : FppfTorsor H}

/-- A section on a closed mark extends after passing to an fppf cover. -/
def Extends (z : Z ⟶ S) {Y : Over S} (m : Over.mk z ⟶ Y) : Prop :=
  ∃ (U : Over S) (_ : Flat U.hom) (_ : LocallyOfFinitePresentation U.hom)
    (_ : Surjective U.hom) (p : U ⟶ Y),
    ∀ ⦃D : Over S⦄ (g : D ⟶ U) (a : D ⟶ Over.mk z), g ≫ p = a ≫ m

/-- The image of a torsor reduction determines its sections on flat tests. -/
theorem Lifting.along_inj (h : Lifting z φ.hom.hom) (a : Along φ P Q) [Flat T.hom] :
    Function.Injective (fun p : T ⟶ P.X => p ≫ a.hom) := by
  intro p q hp
  obtain ⟨g, hg, _⟩ := P.simplyTransitive p q
  have he : g ≫ φ.hom.hom = 1 := (Q.simplyTransitive (p ≫ a.hom) (q ≫ a.hom)).unique
    (by rw [← a.equivariant, hg]) (by rw [one_smul]; exact hp)
  have hg' : g = 1 := h.inj (by dsimp only; rw [he, MonObj.one_comp])
  rwa [hg', one_smul] at hg

private theorem flat_tensor (U T : Over S) [Flat U.hom] [Flat T.hom] :
    Flat (U ⊗ T).hom := by rw [Over.tensorObj_hom]; infer_instance

private theorem descend_lift [Flat U.hom] [Surjective U.hom] [LocallyOfFinitePresentation U.hom]
    [Flat T.hom] (h : Lifting z φ.hom.hom) (b : Along φ R Q) (x : T ⟶ Q.X)
    (r : T ⊗ U ⟶ R.X) (hr : r ≫ b.hom = fst T U ≫ x) :
    ∃ q : T ⟶ R.X, q ≫ b.hom = x := by
  have : Flat (T ⊗ U).hom := flat_tensor _ _
  have : Flat ((T ⊗ U) ⊗ U).hom := flat_tensor _ _
  have : EffectiveEpi (fst T U).left := by
    change EffectiveEpi (Limits.pullback.fst T.hom U.hom)
    infer_instance
  have he : fst (T ⊗ U) U ≫ r =
      CartesianMonoidalCategory.lift (fst (T ⊗ U) U ≫ fst T U) (snd _ _) ≫ r := by
    apply h.along_inj b
    dsimp only
    rw [Category.assoc, Category.assoc, hr, lift_fst_assoc, Category.assoc]
  obtain ⟨q, hq⟩ := CocycleTorsor.exists_desc (fst T U) r (by
    intro D a c hac
    have e := congrArg (fun k => CartesianMonoidalCategory.lift a (c ≫ snd T U) ≫ k) he
    rw [lift_fst_assoc, comp_lift_assoc, lift_fst_assoc, lift_snd, hac, ← comp_lift,
      lift_fst_snd, Category.comp_id] at e
    exact e)
  exact ⟨q, CocycleTorsor.hom_ext_of_effectiveEpi (fst T U) (by rw [← Category.assoc, hq, hr])⟩

/-- A local pair of sections with equal images identifies the two reductions. -/
theorem iso_of_local [Flat U.hom] [Surjective U.hom] [LocallyOfFinitePresentation U.hom]
    [Flat G.X.hom] (h : Lifting z φ.hom.hom) (a : Along φ P Q) (b : Along φ R Q)
    (p : U ⟶ P.X) (r : U ⟶ R.X) (he : p ≫ a.hom = r ≫ b.hom) : Nonempty (P ≅ R) := by
  let g := P.difference (snd P.X U ≫ p) (fst P.X U)
  have hg : g • (snd P.X U ≫ p) = fst P.X U := P.difference_smul _ _
  obtain ⟨f, hf⟩ := descend_lift h b a.hom (g • (snd P.X U ≫ r)) (by
    rw [b.equivariant, Category.assoc, ← he, ← Category.assoc, ← a.equivariant, hg])
  have : Flat (G.X ⊗ P.X).hom := flat_tensor _ _
  have heq : (fst G.X P.X • snd G.X P.X) ≫ f = fst G.X P.X • (snd G.X P.X ≫ f) := by
    apply h.along_inj b
    dsimp only
    rw [Category.assoc, hf, a.equivariant, b.equivariant, Category.assoc, hf]
  have c : P.EquivariantMap R.X := ⟨f, by
    intro D t s
    have e := congrArg (fun k => CartesianMonoidalCategory.lift t s ≫ k) heq
    rw [← Category.assoc, ModObj.comp_smul, lift_fst, lift_snd, ModObj.comp_smul,
      lift_fst, lift_snd_assoc] at e
    exact e⟩
  exact ⟨(Groupoid.isoEquivHom _ _).symm c.toHom⟩

/-- Correct a lift of the second frame by the unique group element lifting
its discrepancy with the first. -/
theorem iso_of_frames [Flat G.X.hom] (h : Lifting z φ.hom.hom)
    (a : Along φ P Q) (b : Along φ R Q) (m : Over.mk z ⟶ P.X) (n : Over.mk z ⟶ R.X)
    (he : m ≫ a.hom = n ≫ b.hom) (hc : Extends z (CartesianMonoidalCategory.lift m n)) :
    Nonempty (P ≅ R) := by
  obtain ⟨U, _, _, _, t, ht⟩ := hc
  let p := t ≫ fst P.X R.X
  let r := t ≫ snd P.X R.X
  let d := Q.difference (r ≫ b.hom) (p ≫ a.hom)
  have hd : Agree z d ((1 : U ⟶ G.X) ≫ φ.hom.hom) := by
    intro D g w hw
    let u : D ⟶ Over.mk z := Over.homMk w hw
    rw [MonObj.one_comp, MonObj.comp_one]
    unfold d p r
    rw [Q.comp_difference]
    simp only [Category.assoc, reassoc_of% (ht g u), lift_fst_assoc, lift_snd_assoc, he]
    exact Q.difference_eq (one_smul _ _)
  obtain ⟨v, hv, _⟩ := h U d 1 hd
  apply iso_of_local h a b p (v • r)
  rw [b.equivariant, hv]
  exact (Q.difference_smul _ _).symm

theorem determines_of_extends {k : Type u} [Field k] {X Z : Over (Spec (.of k))}
    (z : Z ⟶ X) {J K : CommGroupScheme X.left} [Smooth J.X.hom] [IsAffineHom J.X.hom]
    (i : J ⟶ K) (h : Lifting z.left (CommGroupScheme.groupHom i).hom.hom)
    (hc : ∀ (Y : Over X.left) [Smooth Y.hom] [Surjective Y.hom]
      (m : Over.mk z.left ⟶ Y), Extends z.left m) : MarkedReduction.Determines z i := by
  intro Q P R a b m n he
  have := P.affine
  have := R.affine
  have hp : Smooth P.X.hom := IntegralTorsorPoint.smooth_of_isIso_leftSMul J.toGrp P.X
    P.flat P.surjective inferInstance P.isIso_leftSMul
  have hr : Smooth R.X.hom := IntegralTorsorPoint.smooth_of_isIso_leftSMul J.toGrp R.X
    R.flat R.surjective inferInstance R.isIso_leftSMul
  have : Smooth (P.X ⊗ R.X).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : Surjective (P.X ⊗ R.X).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : Flat J.toGrp.X.hom := inferInstanceAs (Flat J.X.hom)
  exact iso_of_frames h a b m n he (hc _ _)

end Langlands.Ngo.Hitchin.CongruenceLift
