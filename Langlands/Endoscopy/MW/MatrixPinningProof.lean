import Langlands.Endoscopy.MW.MatrixPinning
import Langlands.Endoscopy.Cover.PinnedDualCentralizer
import Langlands.Endoscopy.Cover.PinnedDualGroupRootsForward
import Langlands.Endoscopy.Cover.PinnedDualGroupChange

/-! # From a pinned matrix action to dual group data -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW
open Generic Parameter Ngo LocalDuality TransferFactor Nonstandard Cover

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

namespace MatrixPinning

private theorem coordinates (D : BasedDatum.{0,0,0}) (t : DualTorus D)
    (χ : characterLattice (complexPin D).torus) :
    characterValues (T := (complexPin D).torus) ((dualTorusSections D).toMonoidHom t) (Multiplicative.ofAdd χ) =
      (t (Multiplicative.ofAdd ((splitDatumEquiv (dualDatum D) ℂ).weightMap χ)) : ℂ) := by
  change characterValues (dualTorusSections D t) (Multiplicative.ofAdd χ) = _
  let e := splitDatumEquiv (dualDatum D) ℂ
  have h : charOf ℂ (e.weightMap χ) = χ := by
    apply e.weightEquiv.injective
    exact (basedChevGroup ℂ (dualDatum D).datum (dualDatum D).base).splitPinningEquiv_weightMap_charOf _
  rw [characterValues_apply, rationalCharacterEval_val, characterEval_apply,
    ← rationalCharacters.groupHom_equivCharacterLattice, AddEquiv.apply_symm_apply,
    ← h, gmPoints_charOf, h]
  simp only [dualTorusSections, MulEquiv.trans_apply]
  erw [MulEquiv.apply_symm_apply]
  exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.apply_symm_apply _

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  [LocallyOfFiniteType H.X.hom] (d : GaloisPinningData F K H)
  {W : Type} [Group W] (L : MatrixLGroup W)

/-- Put the canonical complex dual into the coordinates of the original splitting. -/
def model (R : MatrixRepresentation (complexDual (pinningDatum d)) (Fin L.n))
    (hR : IsClosedSubgroup R) (he : R.rationalMatrix.range = L.dual) :
    PinnedDualGroup d.toSplitPinning.rootDatum d.toSplitPinning.base L where
  group := complexDual (pinningDatum d)
  affine := (complexPin (pinningDatum d)).isConnectedReductive.isAffineHom
  pinning := complexPin (pinningDatum d)
  rep := R
  isClosedSubgroup := hR
  datum := splitDatumEquiv (dualDatum (pinningDatum d)) ℂ
  mem_base_iff := fun i => (basedChevGroup ℂ (dualDatum (pinningDatum d)).datum
    (dualDatum (pinningDatum d)).base).splitPinning_simple_iff i
  dual_eq := he.symm
  torusPoint := (dualTorusSections (pinningDatum d)).toMonoidHom
  characterValues_torusPoint := by
    intro t χ
    exact coordinates (pinningDatum d) t χ

omit [LocallyOfFiniteType H.X.hom] in
theorem roots (D : PinnedDualGroup d.toSplitPinning.rootDatum d.toSplitPinning.base L)
    (θ : D.pinning.Iso D.pinning) (g : ComplexGL L.n)
    (hθ : ∀ z, D.matrix (rationalPoints.map θ.groupIso.hom z) = g * D.matrix z * g⁻¹)
    (i : d.rootIndex) (hi : i ∈ d.toSplitPinning.base.support) :
    ∃ j ∈ d.toSplitPinning.base.support, ∀ c, g * D.rootEmbedding i c * g⁻¹ = D.rootEmbedding j c := by
  let a : D.pinning.base.support := ⟨_, D.mem_pinning_base hi⟩
  let a' := θ.simpleIndex a
  have hi' := (D.mem_base_iff a').mp a'.property
  refine ⟨_, hi', fun c => ?_⟩
  have he : (⟨_, D.mem_pinning_base hi'⟩ : D.pinning.base.support) = a' :=
    Subtype.ext (Equiv.symm_apply_apply D.datum.indexEquiv a')
  rw [D.rootEmbedding_of_mem hi, D.rootEmbedding_of_mem hi', he]
  simp only [MonoidHom.comp_apply, PinnedDualGroup.simpleRootPoint, MonoidHom.mk'_apply]
  rw [← hθ, θ.map_rationalPoint]

theorem torus (hd : IsRationalSplitting d) (q : W →* Gal(K/F)) (w : W)
    (t : PinnedDualTorus d) :
    dualPointAction (pinningDatum d) (pinningStar d (q w)) (dualSection (pinningDatum d) t) =
      dualSection (pinningDatum d) (TransferFactor.dualAct q
        (cocharacterLattice.galoisRepresentation F K d.torus) w t) := by
  rw [dualPointAction_section]
  refine congrArg (dualSection (pinningDatum d)) ?_
  apply MonoidHom.ext
  intro y
  apply congrArg t
  apply congrArg Multiplicative.ofAdd
  exact congrArg (fun a : d.toSplitPinning.rootDatum.Aut => a.coweightMap y.toAdd)
    (d.starAction_eq_galoisAction (q w) (hd.1 _))

end MatrixPinning

open MatrixPinning

theorem matrixPinning : MatrixPinningStatement := by
  intro F K _ _ _ H _ _ d hd W _ q L R hR he hl
  let D := model d L R hR he
  refine ⟨D.rootEmbedding, hd, fun t => D.matrix_mem_group (dualSection (pinningDatum d) t), D.torusEmbedding_injective,
    PinnedDualGroup.centralizer F K _ _ _ _ W L D, PinnedDualGroup.roots F K _ _ _ _ W L D,
    fun _ hi => D.isDualRootHom hi, fun _ hi => D.rootEmbedding_injective hi, ?_⟩
  intro w
  obtain ⟨g, hg, h⟩ := hl w
  refine ⟨g, hg, ?_, ?_⟩
  · intro t
    exact (h (dualSection (pinningDatum d) t)).symm.trans
      (congrArg R.rationalMatrix (torus d hd q w t))
  · let A := pinningDatum d
    let θ := (complexPin A).isoOfBasedRootDatumAut
      (splitOuterEquiv (dualDatum A) ℂ (flipBased A.datum A.base (pinningStar d (q w))))
    exact roots d L D θ g h

end Langlands.Endoscopy.MW
