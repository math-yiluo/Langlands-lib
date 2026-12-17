import Langlands.Ngo.CameralTwistedRoot
import Langlands.Ngo.CentralizerFrames
import Langlands.GroupScheme.Lie.VectorActionProof

/-! # The cameral isomorphism for the twisted Kostant centralizer -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z
open CategoryTheory.Limits

namespace Langlands.Ngo
namespace Cameral

variable {k : Type u} [Field k] {X : Type u} [AddCommGroup X] {I : Type w} [Finite I]
  {Y : Type z} [AddCommGroup Y] {P : RootDatum I X Y} {S : Scheme.{u}}
  {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {M N : GroupScheme A.base.bundle.left}

/-- Transport of the root realization along a group scheme isomorphism. -/
theorem Evaluation.IsRoot.precompIso {e : Evaluation A M} (he : e.IsRoot) (d : N ≅ M) :
    (e.precomp d.hom).IsRoot := by
  intro E _ Q θ δ T c
  constructor
  · intro x y h
    rw [Evaluation.inFrames_precomp, Evaluation.inFrames_precomp] at h
    exact (cancel_mono d.hom.hom.hom).mp ((he δ c).1 h)
  · rw [← (he δ c).2]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, (Evaluation.inFrames_precomp e d.hom δ c x).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨x ≫ d.inv.hom.hom, ?_⟩
      rw [Evaluation.inFrames_precomp, Category.assoc]
      have hi : d.inv.hom.hom ≫ d.hom.hom.hom = 𝟙 _ :=
        congrArg (fun g => g.hom.hom) d.inv_hom_id
      rw [hi, Category.comp_id]

/-- Evaluate on an identified copy of the root subgroup. -/
def TwistedRoot.evaluation {F : TwistedFixed A} (R : TwistedRoot F) (d : M ≅ R.group.toGrp) :
    Evaluation A M :=
  (F.evaluation.precomp R.incl).precomp d.hom

theorem TwistedRoot.evaluation_isRoot {F : TwistedFixed A} (R : TwistedRoot F)
    (d : M ≅ R.group.toGrp) : (R.evaluation d).IsRoot :=
  Evaluation.IsRoot.precompIso R.root d

end Cameral

namespace ToralTwist.KostantPair

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle} {T R : Over S}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)

/-- The stabilizer of the descended Kostant section. -/
abbrev centralizer : GroupScheme A.base.bundle.left :=
  fibreGroup U.adjointAction K.pair.sectionMap

/-- The underlying group element of a point of the Kostant centralizer. -/
def groupElement {c : T ⟶ A.base.bundle} (y : Over.mk c.left ⟶ K.centralizer.X) :
    T ⟶ B.bundle.X :=
  (Over.isoMk (Iso.refl _) c.w : T ≅ (Over.map A.base.bundle.hom).obj (Over.mk c.left)).hom ≫
    baseChangePointsEquiv A.base.bundle.hom B.bundle _
      (y ≫ (fibreInclusion U.adjointAction K.pair.sectionMap).hom.hom)

/-- In each outer frame on an affine test, identify the section with a split
centralizer point and evaluate the split comparison at the given toral lift. -/
def IsCameralEvaluation (u : Cameral.Evaluation A K.centralizer) : Prop :=
  ∃ j : affinePointFunctor (regularCentralizer (adjointAction G) ε) ⟶ Cameral.fixed k p.rootDatum,
    Cameral.IsComparison p (adjointAction G) ε j ∧
    ∀ {T : Over S} {c : T ⟶ A.base.bundle} (r : Cameral.Frame A (.id ρ) c)
      (C : Type u) [CommRing C] [Algebra k C]
      (i : (Over.map f).obj T ≅ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)))
      (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C),
      ((Over.mapPullbackAdj f).homEquiv T _).symm r.x ≫ (toralSpaceIso k e).hom =
        i.hom ≫ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom x).op →
      ∀ y : Over.mk c.left ⟶ K.centralizer.X,
        ∃ z : affinePoints (regularCentralizer (adjointAction G) ε) (Cameral.testAt p.rootDatum x),
          ((B.splitGroupFrame r.s).symm (K.groupElement y)).left =
            i.hom.left ≫ (z ≫ (regularCentralizerInclusion (adjointAction G) ε).hom.hom).left ≫
              pullback.fst G.X.hom (toralBase k p.rootDatum).hom ∧
          ∀ lam : characterLattice p.torus,
            u.eval r y (.ofAdd (e.weightEquiv lam)) =
              Units.map i.hom.left.appTop.hom.toMonoidHom
                (Units.map (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom.toMonoidHom
                  (Units.map (Cameral.evaluation p.rootDatum x).toMonoidHom
                    ((j.app (Cameral.testAt p.rootDatum x) z).val (.ofAdd lam))))

end ToralTwist.KostantPair

/-- Comparison of the actual twisted Kostant centralizer with the cameral
root subgroup, with the normalization fixed by split character evaluations. -/
def CameralTwistedComparisonStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G}, GoodCharacteristic k p.base →
  ∀ {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
    {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
    {β : D →* p.basedRootDatumAut},
    (∀ d x, e.weightEquiv ((β d).val.weightEquiv x) = (a d).weightEquiv (e.weightEquiv x)) →
  ∀ {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
      (p.basedRootDatumAutLift.comp β))}
    {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
    {U : RelativeVector B.bundle}
    {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
    (K : ToralTwist.KostantPair p e A B V W U χ ε)
    (F : Cameral.TwistedFixed A) (R : Cameral.TwistedRoot F),
      ∃! d : K.centralizer ≅ R.group.toGrp,
        K.IsCameralEvaluation (R.evaluation d)

end Langlands.Ngo
