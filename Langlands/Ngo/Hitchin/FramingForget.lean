import Langlands.Ngo.Hitchin.FramingReassociation
import Langlands.Ngo.Hitchin.ReductionLifting
import Langlands.AlgebraicGeometry.EtaleEquivalenceRelationPresentation

/-! # The homomorphism forgetting a frame -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.AlgebraicSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.Ngo.Hitchin.Framing

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J₀ : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}

local notation "Y" => Over.mk (projection X (Over.mk t))
local notation "J" => CommGroupScheme.toGrp (centralizer X J₀ p)

variable (P : UnframedPicardRepresentation (Over.mk (projection X (Over.mk t))) (centralizer X J₀ p))
  (E : RigidifiedRepresentation X J₀ p x)

/-- The forgetful map is determined on every object, for any presentation
of the underlying bundle on the reassociated family. -/
def Forgets (f : E.group.toGrp ⟶ P.group.toGrp) : Prop :=
  ∀ (T : Over (Spec (.of Ω))) (F : rigidifiedFiber X J₀ p x T) (G : Bun Y J T),
    ((onFramedTest X J₀ p T).obj G ⟶ F.torsor) → E.point F ≫ f.hom.hom = P.point G

theorem forget_hom : ∃ f : E.group.toGrp ⟶ P.group.toGrp, Forgets P E f := by
  let U : rigidifiedFiber X J₀ p x E.group.X := E.universal
  have := onFramedTest_equiv X J₀ p E.group.X
  let A := onFramedTest X J₀ p E.group.X
  let W : Bun Y J E.group.X := A.objPreimage U.torsor
  let i := A.objObjPreimageIso U.torsor
  let g := P.point W
  have hg (T : Over (Spec (.of Ω))) (F : rigidifiedFiber X J₀ p x T)
      (G : Bun Y J T) (l : (onFramedTest X J₀ p T).obj G ⟶ F.torsor) :
      E.point F ≫ g = P.point G := by
    have := onFramedTest_equiv X J₀ p T
    let b := E.point F
    obtain ⟨a⟩ := E.universal_property F
    refine (P.point_restrict b W).symm.trans (P.point_hom ?_)
    exact (onFramedTest X J₀ p T).preimage
      ((restrictIso X J₀ p b W).inv ≫
        (reindex J₀.toGrp ((parameterTests X p).map b)).map i.hom ≫
        a.default.torsorMap ≫ inv l)
  have : IsMonHom g := by
    apply Semidirect.isMonHom_of_mul_comp
    intro T u v
    have := onFramedTest_equiv X J₀ p T
    let B := onFramedTest X J₀ p T
    obtain ⟨F,rfl⟩ := E.point_surjective T u
    obtain ⟨L,rfl⟩ := E.point_surjective T v
    let G := B.objPreimage F.torsor
    let H := B.objPreimage L.torsor
    let c := (B.objObjPreimageIso F.torsor).hom
    let d := (B.objObjPreimageIso L.torsor).hom
    obtain ⟨D,_⟩ := P.product T G H
    obtain ⟨D',_⟩ := E.product T F L
    rw [← E.point_product F L D', hg T (F.product L D') D.Q ((product X J₀ p D).map D' c d),
      hg T F G c, hg T L H d, P.point_product D]
  exact ⟨Grp.homMk g, hg⟩

theorem Forgets.compatible {f : E.group.toGrp ⟶ P.group.toGrp} (hf : Forgets P E f)
    (T : Over (Spec (.of Ω))) (F : rigidifiedFiber X J₀ p x T) :
    ∃ G : Bun Y J T, Nonempty ((onFramedTest X J₀ p T).obj G ≅ F.torsor) ∧
      E.point F ≫ f.hom.hom = P.point G := by
  have := onFramedTest_equiv X J₀ p T
  let e := (onFramedTest X J₀ p T).objObjPreimageIso F.torsor
  exact ⟨_,⟨e⟩,hf T F _ e.hom⟩

/-- Pull a bundle back to the torsor at the mark. Its tautological point
supplies the frame over this cover of the parameter. -/
theorem Forgets.locallySurjective {f : E.group.toGrp ⟶ P.group.toGrp} (hf : Forgets P E f) :
    CategoryTheory.Presheaf.IsLocallySurjective (Scheme.fppfTopology.over _)
      ((schemeYoneda _).map f.hom.hom) := by
  constructor
  intro T z
  let y : T ⟶ P.group.X := z.down
  refine P.cover_of_realize y _ ?_
  intro S a G hG
  let W := (onFramedTest X J₀ p S).obj G
  let m := markedTest X (testProjection (Over.mk t) S ≫ x)
  let Z := W.pullback m.hom
  let V : Over (Spec (.of Ω)) := Over.mk (Z.X.hom ≫ S.hom)
  let b : V ⟶ S := Over.homMk Z.X.hom rfl
  have : Flat b.left := inferInstanceAs (Flat Z.X.hom)
  have : LocallyOfFinitePresentation b.left := inferInstanceAs (LocallyOfFinitePresentation Z.X.hom)
  have : Surjective b.left := inferInstanceAs (Surjective Z.X.hom)
  apply (Scheme.fppfTopology.over _).superset_covering _ (generate_singleton_mem_fppfTopology b)
  rw [Sieve.generate_le_iff, Presieve.singleton_le_iff]
  let n := markedTest X (testProjection (Over.mk t) V ≫ x)
  let c := (parameterTests X p).map b
  let r : (Over.map c.left).obj n ⟶ W.X := Over.homMk (Limits.pullback.fst W.X.hom m.hom)
    ((Limits.pullback.condition (f := W.X.hom) (g := m.hom)).trans (testMark_natural X p x b))
  let F : rigidifiedFiber X J₀ p x V := ⟨(reindex J₀.toGrp c).obj W,
    (W.pullbackPointsEquiv c.left n).symm r⟩
  refine ⟨ULift.up (E.point F), ULift.ext ?_⟩
  change E.point F ≫ f.hom.hom = (b ≫ a) ≫ y
  rw [hf V F _ (restrictIso X J₀ p b G).inv, P.point_restrict, hG, Category.assoc]

end Langlands.Ngo.Hitchin.Framing
