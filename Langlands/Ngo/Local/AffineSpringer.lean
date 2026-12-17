import Langlands.GroupScheme.Loop.SpringerSpecialization
import Langlands.GroupScheme.Loop.PicardFunctor
import Langlands.GroupScheme.Lie.VectorSchemeProof
import Langlands.GroupScheme.StabilizerTransportProof
import Langlands.Ngo.RegularCentralizer
import Langlands.Ngo.KostantSection
import Langlands.Ngo.LieRegular

/-! # The affine Springer fibre of a split pinned group -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Local

variable {k : Type u} [Field k] (kv : Type u) [Field kv] [Algebra k kv]

/-- The base map of the formal disc with residue field `kv`. -/
abbrev springerDiscStructure (k : Type u) [Field k] (kv : Type u) [Field kv] [Algebra k kv] :
    Spec (CommRingCat.of (PowerSeries kv)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom ((PowerSeries.C (R := kv)).comp (algebraMap k kv)))

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))
    (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum)
    (ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G)

/-- Integral characteristic parameters on the disc. -/
abbrev DiscParameter := Over.mk (springerDiscStructure k kv) ⟶ toralBase k p.rootDatum

variable {kv} (a : DiscParameter kv p)

/-- Regular semisimplicity only on the puncture. -/
def GenericRegular : Prop :=
  Set.range (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries kv) (LaurentSeries kv))) ≫
    a.left) ⊆ toralRegular k p.rootDatum

/-- The reference point is the value of the section at the integral invariant. -/
def springerDatum : SpringerDatum (k := CommRingCat.of kv)
    ((baseChange (springerDiscStructure k kv)).obj G) :=
  SpringerDatum.specialize (k := CommRingCat.of kv) b (springerDiscStructure k kv) (a ≫ ε)
    (lieRegular p b)

/-- The affine Springer fibre as a subfunctor of the affine Grassmannian. -/
abbrev affineSpringer := (springerDatum p b ε a).fibre

/-- The subfunctor where the section is regular everywhere on the disc. -/
abbrev regularSpringer := (springerDatum p b ε a).regularPart

open FppfTorsor FppfTorsor.TwistBaseChange

local instance : ModObj ((baseChange (springerDiscStructure k kv)).obj G).X
    (springerDatum p b ε a).V := (springerDatum p b ε a).action

instance toralBase_affineHom : IsAffineHom (toralBase k p.rootDatum).hom := by
  let : IsAffine (toralBase k p.rootDatum).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (toralInvariants k p.rootDatum))))
  exact isAffineHom_of_isAffine _

/-- The invariant of every framed section is the prescribed parameter on
the entire disc, after arbitrary coefficient change. -/
theorem section_invariant (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    {A : CommAlgCat.{u} (CommRingCat.of kv)}
    {x : Framed ((baseChange (springerDiscStructure k kv)).obj G) A}
    (s : (springerDatum p b ε a).Sections x)
    {W : Over (discSpec A).left} (q : W ⟶ x.P.X) :
    point (springerDiscStructure k kv) (Lie.vectorScheme G) _ (SectionMap.value s.val q) ≫ χ =
      basePoint (Z := Over.mk (springerDiscStructure k kv)) ((Over.map (discSpec A).hom).obj W) ≫ a := by
  have : IsSeparated ((Over.pullback (springerDiscStructure k kv)).obj (toralBase k p.rootDatum)).hom := by
    change IsSeparated (pullback.snd (toralBase k p.rootDatum).hom (springerDiscStructure k kv))
    infer_instance
  apply (SpringerDatum.specialize_section_iff (k := CommRingCat.of kv) b (lieRegular p b)
    χ ε hε.1 a (SectionMap.value s.val q)).mp
  exact s.invariant (SpringerDatum.specialize_invariant (k := CommRingCat.of kv)
    b (a ≫ ε) (lieRegular p b) (hχ.adjoint_hom b hb)) q

/-- The regular centralizer specialized at the integral parameter. -/
abbrev localCentralizer := (baseChange a.left).obj (regularCentralizer b ε)

instance localCentralizer_affine : IsAffineHom (localCentralizer p b ε a).X.hom := by
  have : IsClosedImmersion (fibreInclusion b ε).hom.hom.left :=
    isClosedSubgroup_fibreInclusion b ε
  have : IsAffineHom ((baseChange (toralBase k p.rootDatum).hom).obj G).X.hom := by
    change IsAffineHom (pullback.snd G.X.hom _)
    set_option backward.isDefEq.respectTransparency false in
      exact MorphismProperty.pullback_snd _ _ (inferInstance : IsAffineHom G.X.hom)
  have : IsAffineHom (regularCentralizer b ε).X.hom := by
    rw [show (regularCentralizer b ε).X.hom = _ from (Over.w (fibreInclusion b ε).hom.hom).symm]
    infer_instance
  change IsAffineHom (pullback.snd (regularCentralizer b ε).X.hom a.left)
  set_option backward.isDefEq.respectTransparency false in
    exact MorphismProperty.pullback_snd _ _ this

instance localCentralizer_comm [IsCommMonObj (regularCentralizer b ε).X] :
    IsCommMonObj (localCentralizer p b ε a).X := by
  change IsCommMonObj ((Over.pullback a.left).obj (regularCentralizer b ε).X)
  infer_instance

instance localCentralizer_smooth [Smooth (regularCentralizer b ε).X.hom] :
    Smooth (localCentralizer p b ε a).X.hom := by
  change Smooth (pullback.snd (regularCentralizer b ε).X.hom a.left)
  infer_instance

/-- The local Picard group functor of the regular centralizer. -/
def localPicard [Smooth (regularCentralizer b ε).X.hom]
    [IsCommMonObj (regularCentralizer b ε).X] :
    CommAlgCat.{u} (CommRingCat.of kv) ⥤ CommGrpCat.{u+1} :=
  Picard.functorOfTwists FppfTorsor.twistedTorsorStatement (localCentralizer p b ε a)

theorem localPicard_forget [Smooth (regularCentralizer b ε).X.hom]
    [IsCommMonObj (regularCentralizer b ε).X] :
    localPicard p b ε a ⋙ forget CommGrpCat =
      grassmannian (k := CommRingCat.of kv) (localCentralizer p b ε a) := rfl

end Langlands.Ngo.Local
