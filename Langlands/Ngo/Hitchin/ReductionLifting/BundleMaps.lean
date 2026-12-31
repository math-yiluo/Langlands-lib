import Langlands.Ngo.Hitchin.ReductionLifting.Realization
import Langlands.GroupScheme.GLFrame.EquivalenceProof
import Langlands.GroupScheme.TorsorExtension

/-! # Equivariance on total spaces and bundle maps -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.FppfTorsor.Excision hiding base

namespace Langlands.Ngo.Hitchin.ReductionLifting

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {S : Scheme.{u}} {Y Y₀ T : Over S} {J K : GroupScheme S}
  {t : Y₀ ⟶ Y} {P₀ : Fiber J Y₀} {P : Fiber J Y} {Q : Fiber K Y} {i : J ⟶ K}

/-- Forget a map along the base changed homomorphism to a map of total spaces. -/
abbrev underlying (A : Along ((baseChange Y.hom).map i) P Q) : total P ⟶ total Q :=
  (Over.map Y.hom).map A.hom

lemma underlying_π (A : Along ((baseChange Y.hom).map i) P Q) :
    underlying A ≫ π Q = π P := Over.OverMorphism.ext (Over.w A.hom)

lemma underlying_equivariant (A : Along ((baseChange Y.hom).map i) P Q) :
    Equivariance i P Q (underlying A) := by
  intro T g p
  let b := p ≫ π P
  let h := liftGroup b g
  let x := liftPoint P p rfl
  have hg : (g ≫ i.hom.hom).left = 𝟙 T.left ≫
      (h ≫ ((baseChange Y.hom).map i).hom.hom).left ≫ pullback.fst K.X.hom Y.hom := by
    rw [Category.id_comp, ← baseChangePointsEquiv_left, baseChangePointsEquiv_comp,
      Over.comp_left, Over.comp_left, baseChangePointsEquiv_left, liftGroup_fst]
  apply Over.OverMorphism.ext
  rw [act_left Q _ _ (𝟙 T.left) _ (x ≫ A.hom) hg (by rw [Category.id_comp]; rfl),
    Category.id_comp, ← A.equivariant, Over.comp_left, act, down_left]
  rfl

lemma along_of_total (A : total P ⟶ total Q) (h : A ≫ π Q = π P) (e : Equivariance i P Q A) :
    ∃ B : Along ((baseChange Y.hom).map i) P Q, underlying B = A := by
  let b : P.X ⟶ Q.X := Over.homMk A.left (congrArg (·.left) h)
  refine ⟨⟨b, ?_⟩, Over.OverMorphism.ext rfl⟩
  intro Z g p
  let u := (Over.map Y.hom).map p
  let x := baseChangePointsEquiv Y.hom J Z g
  have he := congrArg (·.left) (e x u)
  have hx : x.left = 𝟙 Z.left ≫ g.left ≫ pullback.fst J.X.hom Y.hom := (Category.id_comp _).symm
  have hg : (x ≫ i.hom.hom).left = 𝟙 Z.left ≫
      (g ≫ ((baseChange Y.hom).map i).hom.hom).left ≫ pullback.fst K.X.hom Y.hom := by
    rw [Category.id_comp, ← baseChangePointsEquiv_left, baseChangePointsEquiv_comp]
  rw [Over.comp_left, act_left P x u _ g p hx (Category.id_comp _).symm,
    act_left Q _ _ _ _ (p ≫ b) hg (Category.id_comp _).symm] at he
  simp only at he
  exact Over.OverMorphism.ext he

lemma iso_of_total (e : total P₀ ⟶ total P) (h : e ≫ π P = π P₀ ≫ t)
    (he : Equivariance (𝟙 J) P₀ P e) :
    ∃ z : P₀ ⟶ (reindex J t).obj P, push z ≫ proj P t = e := by
  obtain ⟨v, hv, hv'⟩ := proj_lift P t e (π P₀) h
  have ev : Equivariance (𝟙 J) P₀ ((reindex J t).obj P) v := by
    intro Z g p
    apply proj_ext P t
    · rw [Category.assoc, hv, he, act_proj, Category.assoc, hv]
    · rw [act_π, Category.assoc, Category.assoc, hv', act_π]
  obtain ⟨B, hb⟩ := along_of_total v hv' ev
  have eqv {Z : Over Y₀.left} (g : Z ⟶ ((baseChange Y₀.hom).obj J).X) (p : Z ⟶ P₀.X) :
      (g • p) ≫ B.hom = g • (p ≫ B.hom) := by
    have hg : g ≫ ((baseChange Y₀.hom).map (𝟙 J)).hom.hom = g := by
      rw [(baseChange Y₀.hom).map_id]
      exact Category.comp_id g
    rw [B.equivariant, hg]
  have := FppfTorsor.isIso_of_equivariant _ _ B.hom eqv
  let z : P₀ ⟶ (reindex J t).obj P := ⟨asIso B.hom, eqv⟩
  exact ⟨z, (congrArg (· ≫ proj P t) hb).trans hv⟩

/-- The lifting result in bundle notation over an arbitrary family satisfying the
geometric conditions used for correction. -/
theorem lift_bundles [CompactSpace S] [CompactSpace Y.left] [Y.left.IsSeparated]
    [IsAffineHom Y.hom] [Smooth J.X.hom] [Smooth K.X.hom] [IsAffineHom J.X.hom]
    [IsAffineHom K.X.hom] (i : J ⟶ K) [Smooth i.hom.hom.left]
    (hS : ∀ (A : S.Opens) (B : S.affineOpens), IsAffineOpen (A ⊓ B.1))
    {D : Param.{u}} {s : Y.left ⟶ Spec D.C} {s₀ : Y₀.left ⟶ Spec (.of (D.C ⧸ D.I))}
    (ht : IsPullback s₀ t.left D.red s) (Q : Fiber K Y) (P₀ : Fiber J Y₀)
    (a₀ : Along ((baseChange Y₀.hom).map i) P₀ ((reindex K t).obj Q)) :
    ∃ (P : Fiber J Y) (A : Along ((baseChange Y.hom).map i) P Q) (z : P₀ ⟶ (reindex J t).obj P),
      z.iso.hom.left ≫ projection J t P ≫ A.hom.left = a₀.hom.left ≫ projection K t Q := by
  let F := underlying a₀ ≫ proj Q t
  have hf : Equivariance i P₀ Q F := by
    intro Z g p
    rw [show F = underlying a₀ ≫ proj Q t from rfl, ← Category.assoc, underlying_equivariant a₀,
      act_proj, Category.assoc]
  have hF : F ≫ π Q = π P₀ ≫ t := by
    rw [show F = underlying a₀ ≫ proj Q t from rfl, Category.assoc, proj_π, ← Category.assoc,
      underlying_π]
  obtain ⟨P, A, e, hA, eA, he, ee, h⟩ := lift_total hS ht hf hF
  obtain ⟨B, rfl⟩ := along_of_total A hA eA
  obtain ⟨z, rfl⟩ := iso_of_total e he ee
  rw [Category.assoc] at h
  exact ⟨P, B, z, congrArg (·.left) h⟩

end Langlands.Ngo.Hitchin.ReductionLifting
