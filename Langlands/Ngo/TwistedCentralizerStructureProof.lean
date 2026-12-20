import Langlands.Ngo.TwistedCentralizerStructure
import Langlands.Ngo.CentralizerFrameIso
import Langlands.Ngo.RegularCentralizerComparisonReduction
import Langlands.GroupScheme.Torus.RelativeCommutative
import Langlands.GroupScheme.RelativeLevi.MultiplicationDescent
import Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-! # Étale descent of the structure of the regular centralizer -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo.ToralTwist.KostantPair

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
  {U : RelativeVector B.bundle} {T : Over S}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)

/-- The identification of section stabilizers in a chosen frame. -/
def sectionGroupIso (s : ρ.F.obj (op T)) (x : (Over.map f).obj T ⟶ toralBase k p.rootDatum) :
    (baseChange x.left).obj (regularCentralizer (adjointAction G) ε) ≅
      (baseChange (A.splitBaseFrame p e s x).left).obj
        (fibreGroup U.adjointAction K.pair.sectionMap) := by
  let c := A.splitBaseFrame p e s x
  let d := Descent.pullbackComparison ε.left x.left (x ≫ ε).left rfl
    (stabilizerGroup (adjointAction G))
  let d' := Descent.pullbackComparison K.pair.sectionMap.left c.left
    (B.splitLieFrame V W U s (x ≫ ε)).left (congrArg Over.Hom.left (K.section_frame s x))
    (stabilizerGroup U.adjointAction)
  exact d ≪≫ B.centralizerIso V W U s (x ≫ ε) ≪≫ d'.symm

end Langlands.Ngo.ToralTwist.KostantPair

namespace Langlands.Ngo

private theorem structure_of_pullback {S X Y : Scheme.{u}} {H : GroupScheme S}
    [IsAffineHom H.X.hom] [Smooth H.X.hom] [IsCommMonObj H.X]
    (c : X ⟶ S) {J : GroupScheme Y} (a : X ⟶ Y)
    (d : (baseChange c).obj H ≅ (baseChange a).obj J) :
    IsAffineHom ((baseChange a).obj J).X.hom ∧ Smooth ((baseChange a).obj J).X.hom ∧
      IsCommMonObj ((baseChange a).obj J).X := by
  let : IsIso d.inv.hom.hom := (Grp.forget _).map_isIso d.inv
  let : IsIso d.inv.hom.hom.left := (Over.forget _).map_isIso d.inv.hom.hom
  refine ⟨?_, ?_, isCommMonObj_of_mono d.inv⟩
  · rw [← Over.w d.inv.hom.hom]
    have : IsAffineHom ((baseChange c).obj H).X.hom :=
      MorphismProperty.pullback_snd (P := @IsAffineHom) H.X.hom c ‹IsAffineHom H.X.hom›
    infer_instance
  · rw [← Over.w d.inv.hom.hom]
    have : Smooth ((baseChange c).obj H).X.hom :=
      inferInstanceAs (Smooth (Limits.pullback.snd H.X.hom c))
    infer_instance

private theorem structure_of_frames {S : Scheme.{u}} {D : Type v} [Group D]
    (ρ : EtaleRightTorsor S D) {C : Over S} (J : GroupScheme C.left)
    (h : ∀ {T : Over S} (c : T ⟶ C), ρ.F.obj (op T) →
      IsAffineHom ((baseChange c.left).obj J).X.hom ∧
      Smooth ((baseChange c.left).obj J).X.hom ∧ IsCommMonObj ((baseChange c.left).obj J).X) :
    IsAffineHom J.X.hom ∧ Smooth J.X.hom ∧ IsCommMonObj J.X := by
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  let 𝒱 := 𝒰.pullback₁ C.hom
  have hi (i : 𝒱.I₀) : IsAffineHom ((baseChange (𝒱.f i)).obj J).X.hom ∧
      Smooth ((baseChange (𝒱.f i)).obj J).X.hom ∧ IsCommMonObj ((baseChange (𝒱.f i)).obj J).X := by
    let T := Over.mk (𝒱.f i ≫ C.hom)
    let r : T ⟶ Over.mk (𝒰.f i) :=
      Over.homMk (𝒰.pullbackHom C.hom i) (𝒰.pullbackHom_map C.hom i)
    exact h (Over.homMk (𝒱.f i) rfl : T ⟶ C) (ρ.F.map r.op (h𝒰 i).some)
  exact ⟨RelativeLevi.property_of_etaleCover @IsAffineHom 𝒱 J.X.hom (fun i => (hi i).1),
    RelativeLevi.smooth_of_etaleCover 𝒱 J (fun i => (hi i).2.1),
    isCommMonObj_of_etaleCover 𝒱 (fun i => (hi i).2.2)⟩

private theorem affine_fibre {S : Scheme.{u}} {G : GroupScheme S} [IsAffineHom G.X.hom]
    {Z C : Over S} [IsSeparated Z.hom] (b : SchemeAction G Z) (ε : C ⟶ Z) :
    IsAffineHom (fibreGroup b ε).X.hom := by
  have : IsClosedImmersion (fibreInclusion b ε).hom.hom.left :=
    isClosedSubgroup_fibreInclusion b ε
  have : IsAffineHom ((baseChange C.hom).obj G).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom C.hom ‹IsAffineHom G.X.hom›
  rw [← Over.w (fibreInclusion b ε).hom.hom]
  infer_instance

theorem twistedCentralizerStructure : TwistedCentralizerStructureStatement.{u,v,w,z} := by
  intro k _ G _ p hc X _ I _ Y _ P e S f D _ ρ a A β B V W U χ ε K
  obtain ⟨hs, hm, _⟩ := regularCentralizerComparison k G p hc (adjointAction G)
    (vectorActions G).adjoint_spec χ K.isCharacteristic ε K.isKostant
  have : IsAffineHom (vectorScheme G).hom := (vectorPoints_spec G).1
  have : IsAffineHom (regularCentralizer (adjointAction G) ε).X.hom :=
    affine_fibre (adjointAction G) ε
  let J := fibreGroup U.adjointAction K.pair.sectionMap
  have h := structure_of_frames ρ (C := A.base.bundle) J (by
    intro T c s
    obtain ⟨x, rfl⟩ := (A.splitBaseFrame p e s).surjective c
    exact structure_of_pullback x.left (A.splitBaseFrame p e s x).left (K.sectionGroupIso s x))
  exact ⟨h.1, h.2.1, h.2.2, fun s x => ⟨K.sectionGroupIso s x⟩⟩

end Langlands.Ngo
