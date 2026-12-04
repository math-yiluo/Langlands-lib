import Langlands.AbelianScheme.RegularModel.SemistableClosedFibreStatement
import Langlands.AbelianScheme.SemistableCurveGeometricFibreProof
import Langlands.AlgebraicGeometry.AffineStalkModelNeighbourhood
import Langlands.AlgebraicGeometry.DvrSmoothFibers
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineSmooth

/-! # Semistability of a model from its geometric closed fibre -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry in
/-- The two geometric fibres of the model are its geometric generic fibre, which is smooth
and geometrically connected, and its geometric closed fibre. -/
theorem regularModelSemistableClosedFibre : RegularModelSemistableClosedFibreStatement.{u} := by
  intro R K _ _ _ _ _ _ C X c x i hc hmodel
  obtain ⟨_, hxproper, hxflat, hi⟩ := hmodel
  constructor
  · intro hx
    exact hx.2.2 (IsLocalRing.closedPoint R)
  · intro hclosed
    refine ⟨hxproper, hxflat, ?_⟩
    intro s
    rcases FlatReducedDvrConnectedness.point_eq_generic_or_closed R s with hs | rfl
    · have hη : s = genericPoint (Spec (.of R)) := by
        rw [genericPoint_eq_bot_of_affine]
        exact hs
      rw [hη]
      let S : Scheme.{u} := Spec (.of R)
      let η := genericPoint S
      let k := S.residueField η
      let L := AlgebraicClosure k
      let e := fractionFieldGenericPointIso (.of R) K
      let b := Spec.algebraMap k L ≫ e.inv
      let t := geometricPointAt S η
      have hb : b ≫ Spec.algebraMap R K = t := by
        have he : e.hom ≫ S.fromSpecResidueField η = Spec.algebraMap R K :=
          fractionFieldGenericPointIso_hom_fromSpecResidueField (.of R) K
        change (Spec.algebraMap k L ≫ e.inv) ≫ Spec.algebraMap R K =
          Spec.algebraMap k L ≫ S.fromSpecResidueField η
        rw [← he, Category.assoc, Iso.inv_hom_id_assoc]
      let q := pullback.snd x t
      have hsquare : pullback.fst x t ≫ x = (q ≫ b) ≫ Spec.algebraMap R K := by
        rw [Category.assoc, hb]
        exact pullback.condition
      let a := hi.lift (pullback.fst x t) (q ≫ b) hsquare
      have hp : IsPullback a q c b := by
        apply IsPullback.of_right _ (hi.lift_snd _ _ _) hi
        rw [hi.lift_fst, hb]
        exact IsPullback.of_hasPullback x t
      have hsm : SmoothOfRelativeDimension 1 q :=
        (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback hp hc.1
      have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
      have : GeometricallyReduced q := Smooth.geometricallyReduced q
      have : IsReduced (pullback x t) :=
        GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian q
      have hconn : ConnectedSpace (↥(pullback x t)) :=
        hc.2.2.geometrically_connectedSpace b a q hp
      refine ⟨inferInstance, hconn, ?_, ?_⟩
      · exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension q 1
      · intro y
        exact Or.inl ((Scheme.Hom.mem_smoothLocus (f := q)).mp (by simp [q.smoothLocus_eq_top]))
    · exact hclosed

open Langlands.AlgebraicGeometry in
/-- The fibre formed using the algebraic closure of the quotient residue field can
be used to check the geometric closed-fibre condition of a regular model. -/
theorem regularModelSemistable_of_quotientResidueField
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hc : IsSmoothProperCurve c) (hmodel : IsRegularProperModel c x i)
    (hclosed : IsSemistableCurveOverField (pullback.snd
      (pullback.snd x (Spec.algebraMap R (IsLocalRing.ResidueField R)))
      (Spec.algebraMap (IsLocalRing.ResidueField R)
        (AlgebraicClosure (IsLocalRing.ResidueField R))))) :
    IsSemistableCurve x := by
  apply (regularModelSemistableClosedFibre R K c x i hc hmodel).mpr
  let S : Scheme.{u} := Spec (.of R)
  let s : S := IsLocalRing.closedPoint R
  let k := IsLocalRing.ResidueField R
  let k' := S.residueField s
  let L := AlgebraicClosure k
  let L' := AlgebraicClosure k'
  let e := closedPointResidueSpecIso R
  let d : CommRingCat.of k ⟶ k' := Spec.preimage e.inv
  have hd : Spec.map d = e.inv := Spec.map_preimage _
  let : Algebra k L' := ((algebraMap k' L').comp d.hom).toAlgebra
  let φ : L →ₐ[k] L' := IsAlgClosed.lift
  let : Algebra L L' := φ.toRingHom.toAlgebra
  let b := Spec.algebraMap L L'
  let α := Spec.algebraMap k L
  let γ := Spec.algebraMap R k
  let t := geometricPointAt S s
  have hcomp : b ≫ α = Spec.algebraMap k' L' ≫ e.inv := by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k L)) =
      Spec.map (CommRingCat.ofHom (algebraMap k' L')) ≫ e.inv
    rw [← hd, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext φ.commutes)
  have he : e.hom ≫ S.fromSpecResidueField s = γ :=
    closedPointResidueSpecIso_hom_fromSpecResidueField R
  have ht : b ≫ (α ≫ γ) = t := by
    rw [← Category.assoc, hcomp, ← he, Category.assoc, Iso.inv_hom_id_assoc]
  let p := pullback.snd x γ
  let pL := pullback.snd p α
  have hp := (IsPullback.of_hasPullback p α).paste_horiz (IsPullback.of_hasPullback x γ)
  have hw : pullback.fst x t ≫ x = (pullback.snd x t ≫ b) ≫ (α ≫ γ) := by
    rw [Category.assoc, ht]
    exact pullback.condition
  let a := hp.lift (pullback.fst x t) (pullback.snd x t ≫ b) hw
  have hpb : IsPullback a (pullback.snd x t) pL b := by
    apply IsPullback.of_right _ (hp.lift_snd _ _ _) hp
    rw [hp.lift_fst, ht]
    exact IsPullback.of_hasPullback x t
  have : IsProper x := hmodel.2.1
  exact isSemistableCurveOverField_of_isPullback hpb hclosed

end Langlands.AbelianScheme
