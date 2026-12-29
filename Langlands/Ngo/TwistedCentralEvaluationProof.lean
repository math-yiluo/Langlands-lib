import Langlands.Ngo.TwistedCentralEvaluation
import Langlands.Ngo.CameralComparisonCenter

/-! # Evaluating the constant section in the cameral comparison -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Ngo
open ToralTwist Cameral
universe u v w z

private theorem central_in_frame :
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {X : Type u} [AddCommGroup X] {I : Type w} [Finite I]
    {Y : Type z} [AddCommGroup Y] {P : RootDatum I X Y}
    {e : RootPairing.Equiv p.rootDatum P} {S : Scheme.{u}} {f : S ⟶ Spec (.of k)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* P.Aut}
    {A : ToralTwist f ρ a} {β : D →* p.basedRootDatumAut}
    {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
      (p.basedRootDatumAutLift.comp β))}
    {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
    {U : RelativeVector B.bundle} {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
    (K : KostantPair p e A B V W U χ ε), GoodCharacteristic k p.base →
    ∀ (E : Cameral.Evaluation A K.centralizer), K.IsCameralEvaluation E →
    ∀ {T : Over S} {c : T ⟶ A.base.bundle} (r : Cameral.Frame A (.id ρ) c)
      {C : Type u} [CommRing C] [Algebra k C]
      (i : (Over.map f).obj T ≅ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)))
      (y : Over.mk c.left ⟶ K.centralizer.X) (t : Lie.AffinePoints p.torus.toGrp C),
      t ≫ p.inclusion.hom.hom ∈ (center G).carrier _ →
      ((B.splitGroupFrame r.s).symm (K.groupElement y)).left =
        i.hom.left ≫ (t ≫ p.inclusion.hom.hom).left →
      (∀ m, E.eval r y (.ofAdd (e.weightEquiv m)) =
        Units.map i.hom.left.appTop.hom.toMonoidHom
          (Units.map (Scheme.ΓSpecIso (.of C)).inv.hom.toMonoidHom
            (SplitCharacterPoint.value m t))) ∧
      ∀ j, E.eval r y (.ofAdd (P.root j)) = 1 := by
  intro k _ G _ p X _ I _ Y _ P e S f D _ ρ a A β B V W U χ ε K hg E hE
    T c r C _ _ i y t ht hy
  obtain ⟨j, hj, hj'⟩ := hE
  let R := CommRingCat.of k
  let b := ((Over.mapPullbackAdj f).homEquiv T _).symm r.x ≫ (toralSpaceIso k e).hom
  let l : CommAlgCat.of k (toralAlgebra k (characterLattice p.torus)) ⟶ CommAlgCat.of k C :=
    ((algSpec.fullyFaithful (R := R)).preimage (i.inv ≫ b)).unop
  have hl : (algSpec R).map l.op = i.inv ≫ b := (algSpec.fullyFaithful (R := R)).map_preimage _
  have hx : b = i.hom ≫ (algSpec R).map (CommAlgCat.ofHom l.hom).op :=
    (Iso.hom_inv_id_assoc i b).symm.trans (congrArg (i.hom ≫ ·) hl.symm)
  obtain ⟨z, hz, he⟩ := hj' r C i l.hom hx y
  have hproj := (cancel_epi i.hom.left).mp (hz.symm.trans hy)
  let := (l.hom.comp (toralInvariants k p.rootDatum).val).toRingHom.toAlgebra
  have : IsScalarTower k (toralInvariants k p.rootDatum) C :=
    IsScalarTower.of_algebraMap_eq fun a =>
      ((l.hom.comp (toralInvariants k p.rootDatum).val).commutes a).symm
  have hb : RepresentsAdjoint G (adjointAction G) := (vectorActions G).adjoint_spec
  constructor
  · intro m
    rw [he]
    apply congrArg (Units.map i.hom.left.appTop.hom.toMonoidHom)
    apply congrArg (Units.map (Scheme.ΓSpecIso (.of C)).inv.hom.toMonoidHom)
    apply Units.ext
    have hc := hj.center hg hb K.isCharacteristic K.isKostant (A := C) z t ht hproj m
    exact (congrArg (evaluation p.rootDatum l.hom) hc).trans
      ((evaluation_tmul p.rootDatum l.hom 1 (SplitCharacterPoint.value m t)).trans
        (by rw [map_one, one_mul]))
  · intro d
    obtain ⟨d, rfl⟩ := e.indexEquiv.surjective d
    obtain ⟨_, _, _, hr⟩ := hj.center_root hg hb K.isCharacteristic K.isKostant
      (A := C) z _ ht hproj
    have hd : P.root (e.indexEquiv d) = e.weightEquiv (p.rootDatum.root d) := by
      simp [RootPairing.Hom.root_weightMap_apply]
    rw [hd, he, hr, map_one, map_one, map_one]

attribute [local instance] finite_weylGroup

theorem twistedCentralEvaluation : TwistedCentralEvaluationStatement.{u,v,w,z} := by
  intro k _ G _ p X _ I _ Y _ P e S f D _ ρ a A β B V W U χ ε K hg E hE
    H a₀ c W₀ J d hd L _ _ b s x C y v z
  let T := Over.mk (𝟙 (Spec (.of L)))
  let m := CameralTorus.projection b T
  have hval (n : X) : chartValue C.char v n =
      Units.map (Scheme.ΓSpecIso (.of L)).hom.hom.toMonoidHom
        (E.eval (Frame.ofLift s x) z (.ofAdd n)) := by
    have hv : baseChangePointsEquiv b J.group.toGrp T v = m ≫ (y ≫ d.hom.hom.hom) := by
      have he : baseChangeBasePointsEquiv b J.group.toGrp v = y ≫ d.hom.hom.hom :=
        MulEquiv.apply_symm_apply _ _
      apply Over.OverMorphism.ext
      rw [baseChangePointsEquiv_left, Over.comp_left, ← he, baseChangeBasePointsEquiv_left]
      exact (Category.id_comp _).symm
    have hm : Units.map m.left.appTop.hom.toMonoidHom =
        MonoidHom.id (Γ(Spec (.of L), ⊤))ˣ := by
      change Units.map (Scheme.Hom.appTop (𝟙 (Spec (.of L)))).hom.toMonoidHom = _
      simp
    apply congrArg (Units.map (Scheme.ΓSpecIso (.of L)).hom.hom.toMonoidHom)
    change Gm.pointsEquiv _ T (v ≫ (CommGroupScheme.groupHom (C.char n)).hom.hom) = _
    rw [C.char_eval, hv, CameralTorus.coordinate, J.naturality, hm, hd]
    rfl
  refine ⟨hval, ?_⟩
  intro hb t ht hy
  let i : (Over.map f).obj ((Over.map a₀).obj (Over.mk b)) ≅
      (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k L)) :=
    Over.isoMk (Iso.refl _) ((Category.id_comp _).trans hb.symm)
  have h := central_in_frame K hg E hE (Frame.ofLift s x) i z t ht
    (hy.trans (Category.id_comp _).symm)
  constructor
  · intro n
    rw [hval, h.1]
    change Units.map _ (Units.map (Scheme.Hom.appTop (𝟙 (Spec (.of L)))).hom.toMonoidHom
      (Units.map _ _)) = _
    apply Units.ext
    simp
  · intro n
    rw [hval, h.2, map_one]

end Langlands.Ngo
