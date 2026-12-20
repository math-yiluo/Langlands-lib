import Langlands.GroupScheme.Loop.SpringerComparison
import Langlands.GroupScheme.Loop.SpringerPicardAction
import Langlands.Ngo.Local.AffineSpringer
import Langlands.Ngo.Local.SpringerOrbitFrames
import Langlands.Ngo.RegularCentralizerComparison

/-! # Local Picard symmetry from the regular centralizer -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.SchemeAction
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Local

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))
    (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum)
    (ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G)

/-- The part of the regular centralizer comparison used for local symmetries. -/
structure SpringerComparison where
  adjoint : Lie.RepresentsAdjoint G b
  characteristic : IsCharacteristicMap p χ
  kostant : IsKostantSection p χ ε
  smooth : Smooth (regularCentralizer b ε).X.hom
  comm : IsCommMonObj (regularCentralizer b ε).X
  hom : (baseChange χ.left).obj (regularCentralizer b ε) ⟶ universalCentralizer b
  extension : IsSectionExtension b χ ε (lieRegular p b) hom
  equivariant : IsEquivariantExtension b χ ε hom

namespace SpringerComparison

/-- Select the unique extension given by the split regular centralizer theorem. -/
def ofComparison (H : RegularCentralizerComparisonStatement.{u})
    (hc : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε) :
    SpringerComparison p b χ ε := by
  let h := H k G p hc b hb χ hχ ε hε
  let e := h.2.2.2.2.1.exists
  exact ⟨hb, hχ, hε, h.1, h.2.1, e.choose, e.choose_spec, h.2.2.2.2.2 _ e.choose_spec⟩

variable {p b χ ε} (c : SpringerComparison p b χ ε)
  {kv : Type u} [Field kv] [Algebra k kv] (a : DiscParameter kv p)

/-- Specialize the comparison to the invariant fibre on the disc. -/
def family : (springerDatum p b ε a).CentralizerFamily (localCentralizer p b ε a)
    ((Over.pullback (springerDiscStructure k kv)).map χ) :=
  SpringerDatum.comparison (k := CommRingCat.of kv) b χ ε
    (c.characteristic.adjoint_hom b c.adjoint) c.kostant.1 c.hom c.equivariant a
    (lieRegular p b)

local instance : IsAffineHom ((baseChange (springerDiscStructure k kv)).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (springerDiscStructure k kv))
  set_option backward.isDefEq.respectTransparency false in
    exact MorphismProperty.pullback_snd _ _ (inferInstance : IsAffineHom G.X.hom)

local instance : IsSeparated (springerDatum p b ε a).V.hom := by
  change IsSeparated (pullback.snd (Lie.vectorScheme G).hom (springerDiscStructure k kv))
  infer_instance

local instance :
    IsSeparated ((Over.pullback (springerDiscStructure k kv)).obj (toralBase k p.rootDatum)).hom := by
  change IsSeparated (pullback.snd (toralBase k p.rootDatum).hom (springerDiscStructure k kv))
  infer_instance

/-- The local Picard functor with the group properties supplied by the comparison. -/
abbrev picard : CommAlgCat.{u} (CommRingCat.of kv) ⥤ CommGrpCat.{u+1} :=
  letI := c.smooth
  letI := c.comm
  localPicard p b ε a

/-- The natural twisting action on the affine Springer fibre. -/
def action : Picard.FunctorAction (c.picard a) (affineSpringer p b ε a).toFunctor :=
  letI := c.smooth
  letI := c.comm
  (c.family a).functorAction Set.univ

/-- The natural twisting action on the regular part. -/
def regularAction : Picard.FunctorAction (c.picard a) (regularSpringer p b ε a).toFunctor :=
  letI := c.smooth
  letI := c.comm
  (c.family a).functorAction (springerDatum p b ε a).regular

theorem regularInclusion_smul {A : CommAlgCat.{u} (CommRingCat.of kv)}
    (j : (c.picard a).obj A) (z : (regularSpringer p b ε a).toFunctor.obj A) :
    (springerDatum p b ε a).regularInclusion.app A (((c.regularAction a).action A).smul j z) =
      ((c.action a).action A).smul j ((springerDatum p b ε a).regularInclusion.app A z) := by
  let := c.smooth
  let := c.comm
  exact (c.family a).regularInclusion_smul j z

variable (h : SmoothSectionOrbit b ε (lieRegular p b))
  (H : FppfTorsor.OrbitFrameTorsorStatement.{u})

/-- The action homomorphism at the Kostant section represents its stabilizer. -/
theorem stabilizer (h : SmoothSectionOrbit b ε (lieRegular p b)) :
    @FppfTorsor.IsOrbitStabilizer _ _ _ _ (springerDatum p b ε a).action
      (c.family a).hom (springerDatum p b ε a).gamma :=
  SpringerDatum.comparison_stabilizer (k := CommRingCat.of kv) b χ ε
    (c.characteristic.adjoint_hom b c.adjoint) c.kostant.1 c.hom c.equivariant a
    (lieRegular p b) c.extension h.range_section

/-- The homomorphism at the reference section is the canonical inclusion over the disc. -/
theorem family_hom (h : SmoothSectionOrbit b ε (lieRegular p b)) :
    (c.family a).hom = (baseChange a.left).map (fibreInclusion b ε) ≫
      (Descent.pullbackComparison (toralBase k p.rootDatum).hom a.left
        (springerDiscStructure k kv) a.w G).hom :=
  SpringerDatum.comparison_hom (k := CommRingCat.of kv) b χ ε
    (c.characteristic.adjoint_hom b c.adjoint) c.kostant.1 c.hom c.equivariant a
    (lieRegular p b) c.extension h.choose

private theorem smooth_disc (p : SplitPinning G) (kv : Type u) [Field kv] [Algebra k kv] :
    Smooth ((baseChange (springerDiscStructure k kv)).obj G).X.hom := by
  let := p.isConnectedReductive.smooth
  change Smooth (pullback.snd G.X.hom (springerDiscStructure k kv))
  infer_instance

include h in
theorem referenceRegular : (springerDatum p b ε a).ReferenceRegular :=
  h.referenceRegular (k := CommRingCat.of kv) (r := springerDiscStructure k kv) a

include c h in
theorem localFrames : (springerDatum p b ε a).LocalFrames :=
  h.localFrames (k := CommRingCat.of kv) (r := springerDiscStructure k kv) a
    (c.characteristic.adjoint_hom b c.adjoint) c.kostant.1

/-- The orbit of the reference section identifies the underlying local
Picard functor with the regular affine Springer functor. -/
def regularOrbitIso (h : SmoothSectionOrbit b ε (lieRegular p b))
    (H : FppfTorsor.OrbitFrameTorsorStatement.{u}) :
    c.picard a ⋙ forget CommGrpCat ≅ (regularSpringer p b ε a).toFunctor := by
  let := c.smooth
  let := c.comm
  let := smooth_disc p kv
  exact (c.family a).regularOrbitIso (referenceRegular a h) H (c.stabilizer a h)
    (c.localFrames a h)

theorem regularOrbitIso_mul {A : CommAlgCat.{u} (CommRingCat.of kv)}
    (j j' : (c.picard a).obj A) :
    (c.regularOrbitIso a h H).hom.app A (j * j') =
      ((c.regularAction a).action A).smul j ((c.regularOrbitIso a h H).hom.app A j') := by
  let := c.smooth
  let := c.comm
  let := smooth_disc p kv
  exact (c.family a).regularOrbit_mul (referenceRegular a h) j j'

private theorem unique_translate {L M : Type (u + 1)} [Group L] (act : L → M → M)
    (e : L ≃ M) (he : ∀ j j', e (j * j') = act j (e j')) (z w : M) :
    ∃! j : L, act j z = w := by
  obtain ⟨x, rfl⟩ := e.surjective z
  obtain ⟨y, rfl⟩ := e.surjective w
  refine ⟨y / x, by change act (y / x) (e x) = e y; rw [← he, div_mul_cancel], ?_⟩
  intro j hj
  rw [← he] at hj
  exact mul_right_cancel ((e.injective hj).trans (div_mul_cancel y x).symm)

include h H in
/-- The regular part is a principal homogeneous space with the chosen section. -/
theorem regularAction_transitive (A : CommAlgCat.{u} (CommRingCat.of kv)) :
    Nonempty ((regularSpringer p b ε a).toFunctor.obj A) ∧
    ∀ z w : (regularSpringer p b ε a).toFunctor.obj A,
      ∃! j : (c.picard a).obj A, ((c.regularAction a).action A).smul j z = w := by
  let e : (c.picard a).obj A ≃ (regularSpringer p b ε a).toFunctor.obj A :=
    ((c.regularOrbitIso a h H).app A).toEquiv
  exact ⟨⟨e 1⟩, unique_translate ((c.regularAction a).action A).smul e
    (c.regularOrbitIso_mul a h H)⟩

/-- On classes represented by loops the action is left multiplication by
the image of the centralizer loop at the reference section. -/
theorem action_coset {A : CommAlgCat.{u} (CommRingCat.of kv)}
    (j : (loop (k := CommRingCat.of kv) (localCentralizer p b ε a)).obj A)
    (g : (loop (k := CommRingCat.of kv) ((baseChange (springerDiscStructure k kv)).obj G)).obj A)
    (z : (affineSpringer p b ε a).toFunctor.obj A) :
    letI := c.smooth
    letI := smooth_disc p kv
    z.val = ofCoset (k := CommRingCat.of kv) ((baseChange (springerDiscStructure k kv)).obj G) A (QuotientGroup.mk g) →
      (((c.action a).action A).smul
        (ofCoset (k := CommRingCat.of kv) (localCentralizer p b ε a) A (QuotientGroup.mk j)) z).val =
      ofCoset (k := CommRingCat.of kv) ((baseChange (springerDiscStructure k kv)).obj G) A
        (QuotientGroup.mk ((c.family a).referenceLoop A j * g)) := by
  intro hz
  let := c.smooth
  let := smooth_disc p kv
  let := c.comm
  exact (c.family a).functorAction_coset Set.univ j g z hz

end SpringerComparison
end Langlands.Ngo.Local
