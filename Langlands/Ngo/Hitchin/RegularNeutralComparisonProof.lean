import Langlands.Ngo.Hitchin.RegularNeutralComparison
import Langlands.Ngo.Hitchin.NeutralReductionProof
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothProof
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Neutral comparison on geometric test curves and at regular marks -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RelativeIdentityComponent

universe u

namespace Langlands.Ngo.Hitchin

/-- Pulling back twice gives geometrically connected fibres when the composite
base map takes values in the open of geometric connectedness. -/
private theorem connected_over_open {S Y Z T : Scheme.{u}} (f : Y ⟶ S) (U : S.Opens)
    [GeometricallyConnected (f ∣_ U)] (b : Z ⟶ S) (t : T ⟶ Z)
    (h : ∀ x : T, b (t x) ∈ U) :
    GeometricallyConnected (pullback.snd (pullback.snd f b) t) := by
  let m := IsOpenImmersion.lift U.ι (t ≫ b) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact h x)
  have hm : m ≫ U.ι = t ≫ b := IsOpenImmersion.lift_fac _ _ _
  have sq := (IsPullback.of_hasPullback (pullback.snd f b) t).paste_horiz
    (IsPullback.of_hasPullback f b)
  rw [← hm] at sq
  exact MorphismProperty.of_isPullback
    (sq.of_right' (isPullback_morphismRestrict f U).flip) ‹GeometricallyConnected (f ∣_ U)›

/-- Apply the neutral inclusion criterion along a map from a geometric curve. -/
private theorem compare_on_curve
    {S : Scheme.{u}} (U : S.Opens) {J J' : CommGroupScheme S}
    [Smooth J.X.hom] [IsAffineHom J.X.hom] [GeometricallyConnected (J.X.hom ∣_ U)]
    (i : J' ⟶ J) (hi : IsRelativeIdentityComponent J.toGrp (CommGroupScheme.groupHom i))
    {L : Type u} [Field L] [IsAlgClosed L] (Y : Over (Spec (.of L)))
    [SmoothOfRelativeDimension 1 Y.hom] [IsProper Y.hom] [GeometricallyConnected Y.hom]
    (b : Y.left ⟶ S) (hb : ∃ y : Y.left, b y ∈ U) :
    let K := (CommGroupScheme.baseChange b).obj J
    let K' := (CommGroupScheme.baseChange b).obj J'
    IsAffineHom K.X.hom ∧ IsAffineHom K'.X.hom ∧ (Anisotropic Y K ↔ Anisotropic Y K') := by
  let K := (CommGroupScheme.baseChange b).obj J
  let j := (CommGroupScheme.baseChange b).map i
  have : Smooth Y.hom := SmoothOfRelativeDimension.smooth 1 Y.hom
  have : ConnectedSpace Y.left := GeometricallyConnected.connectedSpace_of_subsingleton Y.hom
  have : IrreducibleSpace Y.left :=
    Langlands.AlgebraicGeometry.irreducibleSpace_of_smooth_connected Y.hom
  have : IsNoetherian Y.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian Y.hom
      __ := QuasiCompact.compactSpace_of_compactSpace Y.hom }
  have : Smooth K.X.hom := inferInstanceAs (Smooth (pullback.snd J.X.hom b))
  have : IsAffineHom K.X.hom :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback J.X.hom b) ‹IsAffineHom J.X.hom›
  have hj : NeutralInclusion j := by
    refine ⟨?_, ?_, b ⁻¹ᵁ U, hb, ?_⟩
    · exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension Y.hom 1
    · exact smoothStructure.2.2 S J.toGrp ‹Smooth J.X.hom› J'.toGrp
        (CommGroupScheme.groupHom i) hi Y.left b
    · intro y hy
      have : GeometricallyConnected (residueFiber K.toGrp y).X.hom :=
        connected_over_open J.X.hom U b (Y.left.fromSpecResidueField y) fun x => by
          rw [Scheme.fromSpecResidueField_apply]
          exact hy
      exact GeometricallyConnected.connectedSpace_of_subsingleton (residueFiber K.toGrp y).X.hom
  exact ⟨‹IsAffineHom K.X.hom›, hj.affine,
    (hj.anisotropic_iff (X := Y) neutralReductionStatement).symm⟩

/-- The geometric criterion of anisotropy for the neutral model, together with
smoothness, affineness on test curves and connectedness at a regular mark. -/
theorem regularNeutralComparison : RegularNeutralComparisonStatement.{u} := by
  intro B X _ _ _ A C rs a J J' _ _ _ i hi
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  intro ha
  have hc (L : Type u) [Field L] [IsAlgClosed L] (s : Spec (.of L) ⟶ A.left) :
      IsAffineHom (testCentralizer X J a (Over.mk s)).X.hom ∧
      IsAffineHom (testCentralizer X J' a (Over.mk s)).X.hom ∧
      (Anisotropic (testCurve X A (Over.mk s)) (testCentralizer X J a (Over.mk s)) ↔
        Finite (componentsAt X J' a s)) := by
    let T := Over.mk s
    let Y := testCurve X A T
    have : SmoothOfRelativeDimension 1 Y.hom :=
      inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst (s ≫ A.hom) X.hom))
    have : IsProper Y.hom := inferInstanceAs (IsProper (pullback.fst (s ≫ A.hom) X.hom))
    have : GeometricallyConnected Y.hom :=
      inferInstanceAs (GeometricallyConnected (pullback.fst (s ≫ A.hom) X.hom))
    refine compare_on_curve rs i hi Y (testParameter X a T).left ?_
    have ht : genericallyRegular X rs (testParameter X a T) = ⊤ := by
      rw [testParameter, genericallyRegular_pullback, ha]
      rfl
    have hm : IsLocalRing.closedPoint L ∈ genericallyRegular X rs (testParameter X a T) := by
      rw [ht]; trivial
    obtain ⟨y, hy, _⟩ := (mem_genericallyRegular X rs _ _).mp hm
    exact ⟨y, hy⟩
  refine ⟨?_, fun p => (hc p.K p.s).1, fun p => (hc p.K p.s).2.1,
    fun L _ _ s => (hc L s).2.2, ?_⟩
  · let j := CommGroupScheme.groupHom i
    have : IsOpenImmersion j.hom.hom.left := hi.isOpenImmersion
    change Smooth J'.toGrp.X.hom
    rw [← Over.w j.hom.hom]
    infer_instance
  · intro x hx
    constructor
    · refine connected_over_open J.X.hom rs a.left (mark X x) ?_
      intro p
      change p ∈ regularAt X rs a x
      rw [hx]; trivial
    · obtain ⟨_, _, hj, _, hconn⟩ := smoothStructure.1 C.left J.toGrp ‹Smooth J.X.hom›
      have : GeometricallyConnected J'.X.hom := hi.geometricallyConnected hj
      exact inferInstanceAs (GeometricallyConnected
        (pullback.snd (pullback.snd J'.X.hom a.left) (mark X x)))

end Langlands.Ngo.Hitchin
