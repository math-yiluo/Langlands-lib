import Langlands.Ngo.Hitchin.FramingForget
import Langlands.Ngo.Hitchin.RigidifiedGroupFunctor

/-! # Projection from framed classes before representing them -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.AlgebraicSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Ngo.Hitchin.Framing

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J₀ : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} (x : Over.mk t ⟶ X)
  (P : UnframedPicardRepresentation (Over.mk (projection X (Over.mk t))) (centralizer X J₀ p))
  {T V : Over (Spec (.of Ω))}

local notation "Y" => Over.mk (projection X (Over.mk t))
local notation "J" => CommGroupScheme.toGrp (centralizer X J₀ p)
local notation "A" => onFramedTest X J₀ p

/-- The unframed class of the underlying torsor on the reassociated curve. -/
def underlyingPoint (F : rigidifiedFiber X J₀ p x T) : T ⟶ P.group.X := by
  have := onFramedTest_equiv X J₀ p T
  exact P.point ((A T).objPreimage F.torsor)

theorem underlyingPoint_eq (F : rigidifiedFiber X J₀ p x T) (G : Bun Y J T)
    (i : (A T).obj G ⟶ F.torsor) : underlyingPoint x P F = P.point G := by
  have := onFramedTest_equiv X J₀ p T
  exact P.point_hom ((A T).preimage (((A T).objObjPreimageIso F.torsor).hom ≫ inv i))

theorem underlyingPoint_hom {F F' : rigidifiedFiber X J₀ p x T} (i : F.torsor ⟶ F'.torsor) :
    underlyingPoint x P F = underlyingPoint x P F' := by
  have := onFramedTest_equiv X J₀ p T
  exact underlyingPoint_eq x P F ((A T).objPreimage F'.torsor)
    (((A T).objObjPreimageIso F'.torsor).hom ≫ inv i)

theorem underlyingPoint_restrict (f : V ⟶ T) (F : rigidifiedFiber X J₀ p x T) :
    underlyingPoint x P ((rigidifiedRestrict X J₀ p x f).obj F) = f ≫ underlyingPoint x P F := by
  have := onFramedTest_equiv X J₀ p T
  let G := (A T).objPreimage F.torsor
  refine (underlyingPoint_eq x P _ _ ?_).trans (P.point_restrict f G)
  exact (restrictIso X J₀ p f G).inv ≫
    (reindex J₀.toGrp ((parameterTests X p).map f)).map ((A T).objObjPreimageIso F.torsor).hom

/-- Forget the mark on classes and take the point of the unframed model. -/
def classProjection : rigidifiedClasses X J₀ p x ⟶ (schemeYoneda _).obj P.group.X where
  app _ := ↾(Quotient.lift (fun F => ULift.up (underlyingPoint x P F)) (by
    rintro F G ⟨i⟩
    exact ULift.ext (underlyingPoint_hom x P i.hom.torsorMap)))
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext
    intro q
    exact Quotient.inductionOn q fun F => ULift.ext (underlyingPoint_restrict x P g.unop F)

/-- Every class of the unframed model lifts fppf locally to a framed class. -/
theorem classProjection_locallySurjective : CategoryTheory.Presheaf.IsLocallySurjective
    (Scheme.fppfTopology.over _) (classProjection x P) := by
  constructor
  intro T z
  let y : T ⟶ P.group.X := z.down
  refine P.cover_of_realize y _ ?_
  intro S a G hG
  let W := (A S).obj G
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
  refine ⟨F.cls, ULift.ext ?_⟩
  change underlyingPoint x P F = (b ≫ a) ≫ y
  rw [underlyingPoint_eq x P F _ (restrictIso X J₀ p b G).inv, P.point_restrict, hG, Category.assoc]

variable [IsAffineHom J₀.X.hom] [Flat J₀.X.hom] [LocallyOfFinitePresentation J₀.X.hom]
attribute [local instance] commTest affineTest flatTest lfpTest

/-- The same projection on sections as a homomorphism for contracted product. -/
def projectionHom (T : Over (Spec (.of Ω))) :
    (rigidifiedGroups X J₀ p x).obj (op T) →* (T ⟶ P.group.X) := by
  refine MonoidHom.mk' (fun q => ((classProjection x P).app (op T) q).down) ?_
  intro u v
  refine Quotient.inductionOn₂ u v fun F L => ?_
  have := onFramedTest_equiv X J₀ p T
  let G := (A T).objPreimage F.torsor
  let H := (A T).objPreimage L.torsor
  let c := ((A T).objObjPreimageIso F.torsor).hom
  let d := ((A T).objObjPreimageIso L.torsor).hom
  obtain ⟨D, _⟩ := P.product T G H
  let D' := rigidifiedContraction X J₀ p x F L
  change ((classProjection x P).app (op T)
    (rigidifiedClass X J₀ p x F * rigidifiedClass X J₀ p x L)).down =
      underlyingPoint x P F * underlyingPoint x P L
  rw [← rigidifiedClass_product X J₀ p x F L D']
  exact (underlyingPoint_eq x P (F.product L D') D.Q ((product X J₀ p D).map D' c d)).trans
    (P.point_product D)

theorem projectionHom_natural (f : V ⟶ T) (q : (rigidifiedGroups X J₀ p x).obj (op T)) :
    projectionHom x P V ((rigidifiedGroups X J₀ p x).map f.op q) = f ≫ projectionHom x P T q :=
  congrArg ULift.down ((classProjection x P).naturality_apply f.op q)

end Langlands.Ngo.Hitchin.Framing
