import Langlands.Ngo.Hitchin.KernelGluingPoints
import Langlands.Ngo.FamilyDiscPatch

/-! # Coordinates at the marks of the geometric curve from formal discs -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.Ngo.Hitchin.KernelGluing

/-- A section of a locally finite type scheme over an algebraically closed field is the
canonical point of the residue field at its closed point, after identifying that residue
field with the base. -/
theorem residueFieldIsoBase_inv_comp {K : Type u} [Field K] [IsAlgClosed K] {S : Scheme.{u}}
    (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f] (p : Spec (.of K) ⟶ S) (hp : p ≫ f = 𝟙 _)
    (v : S) (hv : IsClosed {v}) (hpv : p (IsLocalRing.closedPoint K) = v) :
    Spec.map (residueFieldIsoBase f v hv).inv ≫ p = S.fromSpecResidueField v := by
  have e : p = pointOfClosedPoint f v hv :=
    ext_of_apply_closedPoint_eq f hp (pointOfClosedPoint_comp _ _ _)
      (hpv.trans (pointOfClosedPoint_apply _ _ _ _).symm)
  rw [e, pointOfClosedPoint, ← Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id,
    Category.id_comp]

variable {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed Ω] (X : Over (Spec (.of k)))
  [LocallyOfFiniteType X.hom] (t : Spec (.of Ω) ⟶ Spec (.of k)) (x : Over.mk t ⟶ X)

/-- The point of the geometric curve marked by an `Ω`-point of the curve. -/
abbrev markPoint : (family X (Over.mk t)).left := mark X x (IsLocalRing.closedPoint Ω)

/-- The residue field at a marked point. -/
abbrev markField : CommRingCat.{u} := (family X (Over.mk t)).left.residueField (markPoint X t x)

/-- The residue field at a marked point, identified with `Ω`. -/
def residueIso : markField X t x ≅ CommRingCat.of Ω :=
  residueFieldIsoBase (projection X (Over.mk t)) _ (isClosed_mark X t x)

theorem residueMap_eq_inv :
    FamilyDisc.residueMap (Over.mk (projection X (Over.mk t))) (markPoint X t x) =
      Spec.map (residueIso X t x).inv := by
  rw [← FamilyDisc.residueMap_eq, residueIso, SpecMap_residueFieldIsoBase_inv]
  rfl

theorem residueIso_inv_mark :
    Spec.map (residueIso X t x).inv ≫ mark X x =
      (family X (Over.mk t)).left.fromSpecResidueField (markPoint X t x) :=
  residueFieldIsoBase_inv_comp _ (mark X x) (mark_projection X x) _ _ rfl

/-- Power series over `Ω` and over the residue field at a mark. -/
def seriesEquiv : PowerSeries Ω ≃+* PowerSeries (markField X t x) :=
  RingEquiv.ofRingHom (PowerSeries.map (residueIso X t x).inv.hom)
    (PowerSeries.map (residueIso X t x).hom.hom)
    (by
      rw [← PowerSeries.map_comp, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id]
      exact RingHom.ext fun a => congrFun PowerSeries.map_id a)
    (by
      rw [← PowerSeries.map_comp, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]
      exact RingHom.ext fun a => congrFun PowerSeries.map_id a)

theorem seriesEquiv_apply (a : PowerSeries Ω) :
    seriesEquiv X t x a = PowerSeries.map (residueIso X t x).inv.hom a := rfl

variable (d : FormalDisc X t)

theorem coordinate_condition :
    Spec.map (CommRingCat.ofHom (PowerSeries.C (R := markField X t x))) ≫
        FamilyDisc.residueMap (Over.mk (projection X (Over.mk t))) (markPoint X t x) =
      (Spec.map (CommRingCat.ofHom (PowerSeries.map (residueIso X t x).inv.hom)) ≫ d.map) ≫
        (Over.mk (projection X (Over.mk t))).hom := by
  rw [residueMap_eq_inv, Category.assoc]
  change _ = _ ≫ d.map ≫ projection X (Over.mk t)
  rw [d.over, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change PowerSeries.C ((residueIso X t x).inv.hom a) =
    PowerSeries.map (residueIso X t x).inv.hom (PowerSeries.C a)
  rw [PowerSeries.map_C]

/-- The disc `d`, read over the residue field at its centre. -/
def coordinateMap : Spec (CommRingCat.of (PowerSeries (markField X t x))) ⟶
    (family (Over.mk (projection X (Over.mk t)))
      (Over.mk (FamilyDisc.residueMap (Over.mk (projection X (Over.mk t)))
        (markPoint X t x)))).left :=
  pullback.lift (Spec.map (CommRingCat.ofHom (PowerSeries.C (R := markField X t x))))
    (Spec.map (CommRingCat.ofHom (PowerSeries.map (residueIso X t x).inv.hom)) ≫ d.map)
    (coordinate_condition X t x d)

theorem coordinateMap_snd :
    coordinateMap X t x d ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (PowerSeries.map (residueIso X t x).inv.hom)) ≫ d.map :=
  pullback.lift_snd _ _ _

theorem coordinateMap_fst :
    coordinateMap X t x d ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (PowerSeries.C (R := markField X t x))) :=
  pullback.lift_fst _ _ _

instance : IsIso (FamilyDisc.residueMap (Over.mk (projection X (Over.mk t))) (markPoint X t x)) := by
  rw [residueMap_eq_inv]
  infer_instance

theorem span_map (m : ℕ) :
    Ideal.span {(PowerSeries.X : PowerSeries (markField X t x)) ^ m} =
      (Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ m}).map (seriesEquiv X t x) := by
  rw [Ideal.map_span, Set.image_singleton, map_pow]
  exact congrArg (fun y => Ideal.span {y ^ m}) (PowerSeries.map_X _).symm

theorem truncation_comp (m : ℕ) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {(PowerSeries.X : PowerSeries (markField X t x)) ^ m}))) ≫
      Spec.map (CommRingCat.ofHom (PowerSeries.map (residueIso X t x).inv.hom)) =
    Spec.map (CommRingCat.ofHom (Ideal.quotientEquiv
        (Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ m})
        (Ideal.span {(PowerSeries.X : PowerSeries (markField X t x)) ^ m})
        (seriesEquiv X t x) (span_map X t x m)
        ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ m}))) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (Ideal.quotientEquiv_mk (Ideal.span {(PowerSeries.X : PowerSeries Ω) ^ m})
    (Ideal.span {(PowerSeries.X : PowerSeries (markField X t x)) ^ m}) (seriesEquiv X t x)
    (span_map X t x m) a).symm

/-- The coordinate at the mark of `x` given by a disc centred at `x`. -/
def coordinate (hd : d.point = x.left) :
    FamilyDisc.Coordinate (Over.mk (projection X (Over.mk t))) (markPoint X t x) where
  disc := FormalDisc.mk (coordinateMap X t x d) (coordinateMap_fst X t x d) (fun m => by
        have : IsIso (Over.mk (FamilyDisc.residueMap (Over.mk (projection X (Over.mk t)))
            (markPoint X t x))).hom :=
          inferInstanceAs (IsIso (FamilyDisc.residueMap (Over.mk (projection X (Over.mk t)))
            (markPoint X t x)))
        rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _
          (pullback.snd _ _), Category.assoc, coordinateMap_snd, ← Category.assoc,
          truncation_comp, Category.assoc,
          MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)]
        exact d.isClosedImmersion m)
  centre := by
    have hm : Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := Ω))) ≫ d.map =
        mark X x := by
      apply pullback.hom_ext
      · rw [Category.assoc]
        change _ ≫ d.map ≫ projection X (Over.mk t) = mark X x ≫ projection X (Over.mk t)
        have h1 : CommRingCat.ofHom (PowerSeries.C (R := Ω)) ≫
            CommRingCat.ofHom (PowerSeries.constantCoeff (R := Ω)) = 𝟙 (CommRingCat.of Ω) := by
          apply CommRingCat.hom_ext
          apply RingHom.ext
          intro a
          change PowerSeries.constantCoeff (PowerSeries.C a) = a
          exact PowerSeries.constantCoeff_C a
        rw [d.over, mark_projection, ← Spec.map_comp, h1, Spec.map_id]
        rfl
      · rw [Category.assoc]
        change d.point = mark X x ≫ (family X (Over.mk t)).hom
        rw [hd]
        exact (pullback.lift_snd _ _ _).symm
    change Spec.map _ ≫ coordinateMap X t x d ≫ pullback.snd _ _ = _
    rw [coordinateMap_snd, ← Category.assoc, ← Spec.map_comp]
    have hr : CommRingCat.ofHom (PowerSeries.map (residueIso X t x).inv.hom) ≫
        CommRingCat.ofHom (PowerSeries.constantCoeff (R := markField X t x)) =
        CommRingCat.ofHom (PowerSeries.constantCoeff (R := Ω)) ≫ (residueIso X t x).inv := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      change PowerSeries.constantCoeff (PowerSeries.map (residueIso X t x).inv.hom a) =
        (residueIso X t x).inv.hom (PowerSeries.constantCoeff a)
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hr, Spec.map_comp, Category.assoc, hm]
    exact residueIso_inv_mark X t x

end Langlands.Ngo.Hitchin.KernelGluing
