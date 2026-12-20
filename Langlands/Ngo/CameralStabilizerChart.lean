import Langlands.Ngo.CameralTwistedComparison
import Langlands.Ngo.CameralFibrePoints

/-! # The stabilizer of the Kostant section in a frame -/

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
namespace ToralTwist.KostantPair

private theorem liftEquiv {L M H G : Type u}
    [MulOneClass L] [MulOneClass M] [MulOneClass H] [MulOneClass G]
    (j : L →* H) (l : M →* G) (e : G ≃* H)
    (hj : Function.Injective j) (hl : Function.Injective l)
    (h : ∀ x, (∃ y, l y = x) ↔ ∃ z, j z = e x) :
    ∃ d : L ≃* M, ∀ z, e.symm (j z) = l (d z) := by
  have lifts (z : L) : ∃ y, l y = e.symm (j z) := (h _).mpr ⟨z, (e.apply_symm_apply _).symm⟩
  choose f hf using lifts
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply hj
      apply e.symm.injective
      rw [← hf, ← hf, hxy]
    · intro y
      obtain ⟨z, hz⟩ := (h (l y)).mp ⟨y, rfl⟩
      exact ⟨z, hl (by rw [hf, hz, MulEquiv.symm_apply_apply])⟩
  refine ⟨{ Equiv.ofBijective f hbij with map_mul' := ?_ }, fun z => (hf z).symm⟩
  intro x y
  change f (x * y) = f x * f y
  apply hl
  rw [hf, map_mul l, hf, hf, map_mul, map_mul]

private def affineTestIso {R : CommRingCat.{u}} (Z : Over (Spec R)) [IsAffine Z.left] :
    Z ≅ (algSpec R).obj ((algΓ R).obj Z) := by
  refine Over.isoMk Z.left.isoSpec ?_
  change Z.left.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ Z.hom.appTop) = Z.hom
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc]
  simp

private theorem affineTestIso_left {R : CommRingCat.{u}} (Z : Over (Spec R)) [IsAffine Z.left] :
    (affineTestIso Z).hom.left = Z.left.toSpecΓ := by
  rfl

private def affineTestPoints {R : CommRingCat.{u}} (H : GroupScheme (Spec R))
    (Z : Over (Spec R)) [IsAffine Z.left] :
    affinePoints H ((algΓ R).obj Z).unop ≃* (Z ⟶ H.X) where
  toFun y := (affineTestIso Z).hom ≫ y
  invFun x := (affineTestIso Z).inv ≫ x
  left_inv _ := Iso.inv_hom_id_assoc _ _
  right_inv _ := Iso.hom_inv_id_assoc _ _
  map_mul' _ _ := MonObj.comp_mul _ _ _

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

/-- The parameter algebra of the affine test in split coordinates. -/
def splitTest (_K : KostantPair p e A B V W U χ ε) (s : ρ.F.obj (op T))
    (c : T ⟶ A.base.bundle) : Cameral.Test k p.rootDatum :=
  ((algΓ (CommRingCat.of (toralInvariants k p.rootDatum))).obj
    (Over.mk ((A.splitBaseFrame p e s).symm c).left)).unop

/-- Restriction of stabilizer points commutes with forgetting to the ambient group. -/
theorem groupElement_natural (i : R ⟶ T) (c : T ⟶ A.base.bundle)
    (y : Over.mk c.left ⟶ K.centralizer.X) :
    K.groupElement (Cameral.overParameter i (b := i ≫ c) rfl ≫ y) = i ≫ K.groupElement y :=
  Cameral.Fibre.point_natural U.adjointAction K.pair.sectionMap c y i
    (Cameral.overParameter i (b := i ≫ c) rfl) rfl

private theorem lifts_iff (s : ρ.F.obj (op T)) (c : T ⟶ A.base.bundle)
    (g : (Over.map f).obj T ⟶ G.X) :
    (∃ y, Cameral.Fibre.point (adjointAction G) ε ((A.splitBaseFrame p e s).symm c) y = g) ↔
    ∃ y, Cameral.Fibre.point U.adjointAction K.pair.sectionMap c y = B.splitGroupFrame s g := by
  rw [Cameral.Fibre.exists_iff, Cameral.Fibre.exists_iff]
  have h := K.section_frame s ((A.splitBaseFrame p e s).symm c)
  rw [Equiv.apply_symm_apply] at h
  rw [h, ← B.splitLieFrame_adjoint, Equiv.apply_eq_iff_eq]

private theorem groupElement_eq (c : T ⟶ A.base.bundle) (y : Over.mk c.left ⟶ K.centralizer.X) :
    K.groupElement y = Cameral.Fibre.point U.adjointAction K.pair.sectionMap c y := rfl

private theorem rawEquiv_exists (s : ρ.F.obj (op T)) (c : T ⟶ A.base.bundle) :
    ∃ d : (Over.mk c.left ⟶ (fibreGroup U.adjointAction K.pair.sectionMap).X) ≃*
        (Over.mk ((A.splitBaseFrame p e s).symm c).left ⟶
          (fibreGroup (adjointAction G) ε).X),
      ∀ y, (B.splitGroupFrame s).symm (Cameral.Fibre.point U.adjointAction K.pair.sectionMap c y) =
        Cameral.Fibre.point (adjointAction G) ε ((A.splitBaseFrame p e s).symm c) (d y) := by
  have : IsAffineHom U.X.hom := U.affine
  have : IsSeparated (vectorScheme G).hom := by
    unfold vectorScheme
    infer_instance
  exact liftEquiv (Cameral.Fibre.point U.adjointAction K.pair.sectionMap c)
    (Cameral.Fibre.point (adjointAction G) ε ((A.splitBaseFrame p e s).symm c))
    (B.splitGroupFrame s) (Cameral.Fibre.point_injective _ _ _)
    (Cameral.Fibre.point_injective _ _ _) (K.lifts_iff s c)

private theorem stabilizerEquiv_exists [IsAffine T.left] (s : ρ.F.obj (op T))
    (c : T ⟶ A.base.bundle) :
    ∃ d : (Over.mk c.left ⟶ K.centralizer.X) ≃*
        affinePoints (regularCentralizer (adjointAction G) ε) (K.splitTest s c),
      ∀ y : Over.mk c.left ⟶ K.centralizer.X, ((B.splitGroupFrame s).symm (K.groupElement y)).left =
        T.left.toSpecΓ ≫ (d y ≫ (regularCentralizerInclusion (adjointAction G) ε).hom.hom).left ≫
          pullback.fst G.X.hom (toralBase k p.rootDatum).hom := by
  let b := (A.splitBaseFrame p e s).symm c
  let Z : Over (Spec (CommRingCat.of (toralInvariants k p.rootDatum))) := Over.mk b.left
  have : IsAffine Z.left := inferInstanceAs (IsAffine T.left)
  let j := affineTestPoints (fibreGroup (adjointAction G) ε) Z
  obtain ⟨d, hd⟩ := K.rawEquiv_exists s c
  refine ⟨d.trans j.symm, ?_⟩
  intro y
  rw [K.groupElement_eq, hd, Cameral.Fibre.point_left]
  have hj : (affineTestIso Z).hom ≫ j.symm (d y) = d y := j.apply_symm_apply _
  change (d y ≫ (fibreInclusion (adjointAction G) ε).hom.hom).left ≫ _ =
    Z.left.toSpecΓ ≫ (j.symm (d y) ≫ (fibreInclusion (adjointAction G) ε).hom.hom).left ≫ _
  rw [← affineTestIso_left Z, ← Category.assoc, ← Over.comp_left,
    ← Category.assoc, hj]

/-- Split coordinates on the stabilizer of the descended Kostant section. -/
def stabilizerEquiv [IsAffine T.left] (s : ρ.F.obj (op T)) (c : T ⟶ A.base.bundle) :
    (Over.mk c.left ⟶ K.centralizer.X) ≃*
      affinePoints (regularCentralizer (adjointAction G) ε) (K.splitTest s c) :=
  Classical.choose (K.stabilizerEquiv_exists s c)

private theorem stabilizerEquiv_def [IsAffine T.left] (s : ρ.F.obj (op T))
    (c : T ⟶ A.base.bundle) :
    K.stabilizerEquiv s c = Classical.choose (K.stabilizerEquiv_exists s c) := rfl

/-- After projection to the split group, the chart is given by the canonical
map from the test to the spectrum of its global sections. -/
theorem stabilizerEquiv_spec [IsAffine T.left] (s : ρ.F.obj (op T)) (c : T ⟶ A.base.bundle)
    (y : Over.mk c.left ⟶ K.centralizer.X) :
    ((B.splitGroupFrame s).symm (K.groupElement y)).left =
      T.left.toSpecΓ ≫
        (K.stabilizerEquiv s c y ≫ (regularCentralizerInclusion (adjointAction G) ε).hom.hom).left ≫
          pullback.fst G.X.hom (toralBase k p.rootDatum).hom := by
  rw [K.stabilizerEquiv_def]
  exact Classical.choose_spec (K.stabilizerEquiv_exists s c) y

end ToralTwist.KostantPair
end Langlands.Ngo
