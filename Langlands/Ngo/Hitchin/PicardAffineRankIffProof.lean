import Langlands.Ngo.Hitchin.PicardAffineRankIff
import Langlands.Ngo.Hitchin.PicardAffineRankProof
import Langlands.Ngo.Hitchin.PicardKernelMapsProof
import Langlands.GroupScheme.RelativeIdentityComponentMap

/-! # Independence of affine rank from the Picard representation -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AbelianScheme
universe u
namespace Langlands.Ngo.Hitchin

namespace UnframedPicardRepresentation

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {J : CommGroupScheme X.left}
  [IsAffineHom J.X.hom] [Smooth J.X.hom]

/-- The extension maps for the identity of the structure group are mutually inverse. -/
lemma groupIso_nonempty (P Q : UnframedPicardRepresentation X J) :
    Nonempty (P.group.toGrp ≅ Q.group.toGrp) := by
  have idMap (A B : UnframedPicardRepresentation X J) :
      ∃ f : A.group.toGrp ⟶ B.group.toGrp, ∀ (T : Over (Spec (.of k))) (F : Bun X J.toGrp T),
        A.point F ≫ f.hom.hom = B.point F := by
    obtain ⟨f, hf⟩ := A.extend_hom B (𝟙 J)
    refine ⟨f, fun T F => hf T F F ?_⟩
    change FppfTorsor.Along ((GroupScheme.baseChange (family X T).hom).map (𝟙 J.toGrp)) F F
    rw [CategoryTheory.Functor.map_id]
    exact FppfTorsor.Along.id F
  have left (A B : UnframedPicardRepresentation X J)
      (f : A.group.toGrp ⟶ B.group.toGrp) (g : B.group.toGrp ⟶ A.group.toGrp)
      (hf : ∀ (T : Over (Spec (.of k))) (F : Bun X J.toGrp T), A.point F ≫ f.hom.hom = B.point F)
      (hg : ∀ (T : Over (Spec (.of k))) (F : Bun X J.toGrp T), B.point F ≫ g.hom.hom = A.point F) :
      f ≫ g = 𝟙 _ := by
    apply Grp.hom_ext
    change f.hom.hom ≫ g.hom.hom = 𝟙 A.group.X
    apply A.local_ext (𝟙 A.group.X)
    intro S a F ha
    rw [Category.comp_id] at ha
    rw [← ha, ← Category.assoc, hf, hg, Category.comp_id]
  obtain ⟨f,hf⟩ := idMap P Q
  obtain ⟨g,hg⟩ := idMap Q P
  exact ⟨⟨f,g,left P Q f g hf hg,left Q P g f hg hf⟩⟩

/-- Transport the identity component along the comparison of the two representations. -/
lemma transfer_ranks [IsAlgClosed k] {P Q : UnframedPicardRepresentation X J} {a d : ℕ}
    (h : HasChevalleyRanks P.group a d) : HasChevalleyRanks Q.group a d := by
  obtain ⟨e⟩ := groupIso_nonempty P Q
  obtain ⟨D,i,hi,hD⟩ := h
  refine ⟨D, Additive.ofMul (CommGroupScheme.groupHom i ≫ e.hom), ?_, hD⟩
  let e' := (Grp.forget _).mapIso e
  change IsRelativeIdentityComponent Q.group.toGrp (CommGroupScheme.groupHom i ≫ e.hom)
  constructor
  · have := hi.isOpenImmersion
    change IsOpenImmersion ((CommGroupScheme.groupHom i).hom.hom.left ≫
      ((Over.forget _).mapIso e').hom)
    infer_instance
  intro T x
  change (∃ y : T ⟶ D.X, y ≫ (CommGroupScheme.groupHom i).hom.hom ≫ e'.hom = x) ↔ _
  constructor
  · rintro ⟨y,rfl⟩
    rw [← Category.assoc]
    exact ((hi.factors_iff T _).mp ⟨y,rfl⟩).comp e.hom
  · intro hx
    obtain ⟨y,hy⟩ := (hi.factors_iff T _).mpr (hx.comp e.inv)
    change y ≫ (CommGroupScheme.groupHom i).hom.hom = x ≫ e'.inv at hy
    refine ⟨y, ?_⟩
    rw [← Category.assoc, hy, Category.assoc, e'.inv_hom_id]
    exact Category.comp_id x

end UnframedPicardRepresentation

theorem picardAffineRankIff : PicardAffineRankIffStatement.{u} := by
  intro k _ _ X J _ _ K j P Q R c d
  refine ⟨c.hasPicardAffineRank, ?_⟩
  rintro ⟨P', a, h⟩
  exact c.hasGlobalDefect (UnframedPicardRepresentation.transfer_ranks (P := P') (Q := P) h)

end Langlands.Ngo.Hitchin
