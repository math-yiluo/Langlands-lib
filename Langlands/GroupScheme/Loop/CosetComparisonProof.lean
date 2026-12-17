import Langlands.GroupScheme.Loop.CosetComparison
import Langlands.GroupScheme.IntegralTorsorPoint
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionSurjective
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! # Comparing loop cosets with framed torsors -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.GroupScheme.Loop

theorem cosetImage : CosetImageStatement.{u} := by
  intro k G hflat hlfp A
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro g h e
    change Quotient.mk _ (ofLoop G g) = Quotient.mk _ (ofLoop G h) at e
    exact QuotientGroup.eq.mpr ((ofLoop_rel_iff G g h).mp (Quotient.exact e))
  · intro x
    constructor
    · rintro ⟨z, hz⟩
      revert hz
      refine Quotient.inductionOn z ?_
      intro g h
      have hrel : (ofLoop G g).Rel x := Quotient.exact h
      obtain ⟨e, _⟩ := hrel
      exact ⟨x.P.sectionOfHom e⟩
    · rintro ⟨s⟩
      let e := x.P.ofSection s
      let g := loopEquiv G A (x.frame ≫ e.iso.inv)
      refine ⟨QuotientGroup.mk g, Quotient.sound ?_⟩
      change (ofLoop G g).Rel x
      refine ⟨e, ?_⟩
      change (loopEquiv G A).symm g ≫ e.iso.hom = x.frame
      unfold g
      rw [MulEquiv.symm_apply_apply, Category.assoc, e.iso.inv_hom_id, Category.comp_id]

private theorem section_over_field (K : Type u) [Field K]
    (H : GroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [Smooth H.X.hom] [IsAffineHom H.X.hom] (P : FppfTorsor H)
    (h : IsAlgClosed K ∨ (Finite K ∧ ConnectedSpace
      ((baseChange (Spec.algebraMap (PowerSeries K) (IsLocalRing.ResidueField (PowerSeries K)))).obj
        H).X.left)) :
    Nonempty (Over.mk (𝟙 (Spec (CommRingCat.of (PowerSeries K)))) ⟶ P.X) := by
  let I := IsLocalRing.maximalIdeal (PowerSeries K)
  have : IsAdicComplete I (PowerSeries K) := by
    unfold I
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  have : IsAffineHom P.X.hom := P.affine
  have hpoint : Nonempty (RingPoint (PowerSeries K) P.X (PowerSeries K)) := by
    rcases h with hK | ⟨hK, hc⟩
    · have : Smooth P.X.hom := IntegralTorsorPoint.smooth_of_isIso_leftSMul H P.X
        P.flat P.surjective inferInstance P.isIso_leftSMul
      apply nonempty_ringPoint_of_residue (PowerSeries K) P.X I
      let L := IsLocalRing.ResidueField (PowerSeries K)
      have : IsAlgClosed L := IsAlgClosed.of_ringEquiv K L PowerSeries.residueFieldOfPowerSeries.symm
      obtain ⟨y, hy⟩ := P.surjective.surj
        (Spec.algebraMap (PowerSeries K) L (IsLocalRing.closedPoint L))
      exact nonempty_ringPoint_of_isAlgClosed (PowerSeries K) P.X L y hy
    · have : Finite (PowerSeries K ⧸ I) :=
        Finite.of_injective _ (PowerSeries.residueFieldOfPowerSeries (k := K)).injective
      exact IntegralTorsorPoint.nonempty_ringPoint (PowerSeries K) I H P.X hc
        P.flat P.surjective inferInstance P.isIso_leftSMul
  obtain ⟨p⟩ := hpoint
  exact ⟨(ringTestSelfIso (PowerSeries K)).inv ≫ p⟩

private theorem affine_baseChange {S T : Scheme.{u}} (H : GroupScheme S) (b : T ⟶ S)
    (h : IsAffineHom H.X.hom) : IsAffineHom ((baseChange b).obj H).X.hom := by
  change IsAffineHom (pullback.snd H.X.hom b)
  set_option backward.isDefEq.respectTransparency false in
    exact MorphismProperty.pullback_snd _ _ h

theorem fieldCosetComparison : FieldCosetComparisonStatement.{u} := by
  intro k G hs ha K hK hA h
  let A := CommAlgCat.of k K
  have hsm : Smooth (discGroup G A).X.hom :=
    inferInstanceAs (Smooth (pullback.snd G.X.hom (discSpec A).hom))
  have haf : IsAffineHom (discGroup G A).X.hom :=
    affine_baseChange G (discSpec A).hom ha
  refine ⟨(cosetImage G A).1, ?_⟩
  intro z
  refine Quotient.inductionOn z ?_
  intro x
  exact ((cosetImage G A).2 x).mpr (@section_over_field K hK (discGroup G A) hsm haf x.P h)

theorem cosetComparison : CosetComparisonStatement.{u} :=
  ⟨cosetImage, fieldCosetComparison⟩

end Langlands.GroupScheme.Loop
