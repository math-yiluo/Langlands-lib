import Langlands.Ngo.OrdinaryMassCriterion
import Langlands.Ngo.OrdinaryKostantProof
import Langlands.Ngo.OrdinaryCosetMassProof
import Langlands.Analysis.Local.CompactOpenIndexHaarProof
import Langlands.Galois.Local.AbsoluteProof

/-! # Common integral subgroups in the ordinary mass comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel ENNReal

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Counting
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
universe u i y

private theorem cancel_common_volume {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (x y q : ℂ) : x / (b * c) = q * (y / (a * c)) ↔ a * x = q * (b * y) := by
  rw [← mul_div_assoc, div_eq_div_iff (mul_ne_zero hb hc) (mul_ne_zero ha hc),
    ← mul_assoc, ← mul_assoc, mul_comm x a, mul_assoc q y b, mul_comm y b]
  exact ⟨fun h => mul_right_cancel₀ hc h, fun h => congrArg (· * c) h⟩

section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (dt : Measure G) [dt.IsHaarMeasure]

private theorem common_volume (U V : Subgroup G) (hU : IsCompact (U : Set G))
    (ho : IsOpen (U : Set G)) (hV : IsCompact (V : Set G)) (hp : IsOpen (V : Set G)) :
    0 < U.relIndex V ∧ 0 < V.relIndex U ∧ ∀ x y q : ℂ,
      (x / (dt.real (U : Set G) : ℂ) = q * (y / (dt.real (V : Set G) : ℂ)) ↔
        (U.relIndex V : ℂ) * x = q * ((V.relIndex U : ℂ) * y)) := by
  let C := U ⊓ V
  have hC : IsOpen (C : Set G) := ho.inter hp
  have := Haar.finiteIndex_subgroupOf_compact_open V U hV ho
  have := Haar.finiteIndex_subgroupOf_compact_open U V hU hp
  have ha : 0 < U.relIndex V := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero
    (H := U.subgroupOf V))
  have hb : 0 < V.relIndex U := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero
    (H := V.subgroupOf U))
  have hc : 0 < dt.real (C : Set G) := ENNReal.toReal_pos
    (hC.measure_pos dt ⟨1, C.one_mem⟩).ne'
    (ne_of_lt (lt_of_le_of_lt (measure_mono (show (C : Set G) ⊆ U from inf_le_left))
      hU.measure_lt_top))
  have mu := congrArg ENNReal.toReal (Haar.relIndex_mul_measure dt U C hU ho hC inf_le_left)
  have mv := congrArg ENNReal.toReal (Haar.relIndex_mul_measure dt V C hV hp hC inf_le_right)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, show C.relIndex U = V.relIndex U from
    Subgroup.inf_relIndex_left _ _] at mu
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, show C.relIndex V = U.relIndex V from
    Subgroup.inf_relIndex_right _ _] at mv
  refine ⟨ha, hb, fun x y q => ?_⟩
  unfold Measure.real
  rw [← mu, ← mv, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_natCast]
  exact cancel_common_volume (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hb.ne')
    (Complex.ofReal_ne_zero.mpr hc.ne') x y q
end

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {J K : CommGroupScheme (Spec (.of F))}
  [IsAffine J.X.left] [IsAffine K.X.left] [LocallyOfFiniteType J.X.hom]
local notation "R" => rationalPoints J.toGrp
local notation "S" => rationalPoints K.toGrp
private local instance : TopologicalSpace R := rationalPointTopology F J.X
private local instance : TopologicalSpace S := rationalPointTopology F K.X
private local instance : MeasurableSpace R := borel _
private local instance : MeasurableSpace S := borel _
private local instance : BorelSpace R := ⟨rfl⟩
private local instance : BorelSpace S := ⟨rfl⟩
private local instance : IsTopologicalGroup R := rationalPoint_isTopologicalGroup F J.toGrp

private theorem model_volumes (i : J.toGrp ≅ K.toGrp)
    (M : IntegralModel ↥𝒪[F] F J.toGrp) (N : IntegralModel ↥𝒪[F] F K.toGrp)
    (dt : pointMeasure J) [dt.IsHaarMeasure] (du : pointMeasure K)
    (h : dt.map (rationalPoints.map i.hom) = du) :
    let U := M.integralPoints
    let V := N.integralPoints.comap (rationalPoints.map i.hom)
    0 < U.relIndex V ∧ 0 < V.relIndex U ∧ ∀ x y q : ℂ,
      (x / (dt.real (U : Set R) : ℂ) = q * (y / (du.real (N.integralPoints : Set S) : ℂ)) ↔
        (U.relIndex V : ℂ) * x = q * ((V.relIndex U : ℂ) * y)) := by
  intro U V
  let e : R ≃ₜ S := {
    toFun := rationalPoints.map i.hom
    invFun := rationalPoints.map i.inv
    left_inv := fun x => by
      rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
        i.hom_inv_id]
      exact Category.comp_id x
    right_inv := fun x => by
      rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
        i.inv_hom_id]
      exact Category.comp_id x
    continuous_toFun := continuous_rationalPointMap F i.hom.hom.hom
    continuous_invFun := continuous_rationalPointMap F i.inv.hom.hom }
  have he : du.real (N.integralPoints : Set S) = dt.real (V : Set R) := by
    unfold Measure.real
    rw [← h, Measure.map_apply (show Measurable (rationalPoints.map i.hom) from e.continuous.measurable)
      N.isOpen_integralPoints_localField.measurableSet]
    rfl
  rw [he]
  exact common_volume dt U V M.isCompact_integralPoints_localField M.isOpen_integralPoints_localField
    (e.isCompact_preimage.mpr N.isCompact_integralPoints_localField)
    (N.isOpen_integralPoints_localField.preimage e.continuous)
end

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra
  fieldL algebraL galoisL closedL cameral_isAffine cameral_locallyOfFiniteType

section
variable (P : OrdinaryPair.{u,i,y})
private local instance : TopologicalSpace (rationalPoints P.J.group.toGrp) :=
  rationalPointTopology P.F P.J.group.X
private local instance : TopologicalSpace (rationalPoints P.K.group.toGrp) :=
  rationalPointTopology P.F P.K.group.X
private local instance : MeasurableSpace (rationalPoints P.J.group.toGrp) := borel _
private local instance : MeasurableSpace (rationalPoints P.K.group.toGrp) := borel _

private theorem matching_pair :
    ∃ (dt : pointMeasure P.J.group) (du : pointMeasure P.K.group), dt.IsHaarMeasure ∧ du.IsHaarMeasure ∧
    ∃ i : P.J.group.toGrp ≅ P.K.group.toGrp, Cameral.MatchesTori P.framed P.J P.K i.hom ∧
      dt.map (rationalPoints.map i.hom) = du := by
  let : BorelSpace (rationalPoints P.J.group.toGrp) := ⟨rfl⟩
  let := rationalPoint_isTopologicalGroup P.F P.J.group.toGrp
  let := rationalPoint_locallyCompactSpace P.F P.J.group.toGrp
  let dt : pointMeasure P.J.group := Measure.haar
  obtain ⟨du, hu, hdu⟩ := (P.existsUnique_matching dt).exists
  exact ⟨dt, du, (by unfold dt; infer_instance), hu, hdu⟩

private theorem compare_indices (dt : pointMeasure P.J.group) (du : pointMeasure P.K.group)
    [dt.IsHaarMeasure] [du.IsHaarMeasure] (i : P.J.group.toGrp ≅ P.K.group.toGrp)
    (hi : Cameral.MatchesTori P.framed P.J P.K i.hom)
    (hmap : dt.map (rationalPoints.map i.hom) = du)
    {M : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp} {N : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp}
    {L : Type u} [Field L] [ValuativeRel L] [Algebra P.F L] [ValuativeExtension P.F L]
    {ρ : Gal(L/P.F)} {hρ : ∀ z : L, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
      z ∈ Set.range (algebraMap ↥𝒪[L] L)}
    (ha :
    ∃ (A : CosetFibre P.s M L ρ hρ) (B : CosetFibre P.t N L ρ hρ),
      Nonempty (P.s.L ≃ₐ[P.F] SeparableClosure P.F) ∧
      ∀ [Finite (Skeleton A.twists)] [Finite (Skeleton B.twists)],
      ∃ (h : GroupoidCardinality.IsFinite A.twists) (g : GroupoidCardinality.IsFinite B.twists),
        letI : TopologicalSpace (rationalPoints P.J.group.toGrp) := rationalPointTopology P.F P.J.group.X
        letI : TopologicalSpace (rationalPoints P.K.group.toGrp) := rationalPointTopology P.F P.K.group.X
        letI : MeasurableSpace (rationalPoints P.J.group.toGrp) := borel _
        letI : MeasurableSpace (rationalPoints P.K.group.toGrp) := borel _
        ∀ (dt : pointMeasure P.J.group) (du : pointMeasure P.K.group) [dt.IsHaarMeasure] [du.IsHaarMeasure],
        P.Matching dt du → ∀ e : P.s.L ≃ₐ[P.F] SeparableClosure P.F,
        (P.Comparison ↔ ∀ ξ, P.IsCompletedParameter e ξ →
          A.weighted h ξ / (dt.real (M.integralPoints : Set (rationalPoints P.J.group.toGrp)) : ℂ) =
          (Nat.card P.k : ℂ) ^ P.exponent *
            (stableCard g / (du.real (N.integralPoints : Set (rationalPoints P.K.group.toGrp)) : ℂ)))) :
    let U := M.integralPoints
    let V := N.integralPoints.comap (rationalPoints.map i.hom)
    0 < U.relIndex V ∧ 0 < V.relIndex U ∧
    ∃ (A : CosetFibre P.s M L ρ hρ) (B : CosetFibre P.t N L ρ hρ),
      Nonempty (P.s.L ≃ₐ[P.F] SeparableClosure P.F) ∧
      ∀ [Finite (Skeleton A.twists)] [Finite (Skeleton B.twists)],
      ∃ (h : GroupoidCardinality.IsFinite A.twists) (g : GroupoidCardinality.IsFinite B.twists),
        0 < (stableCard h).re ∧ 0 < (stableCard g).re ∧
        ∀ e : P.s.L ≃ₐ[P.F] SeparableClosure P.F,
        (P.Comparison ↔ ∀ ξ, P.IsCompletedParameter e ξ →
          (U.relIndex V : ℂ) * A.weighted h ξ =
            (Nat.card P.k : ℂ) ^ P.exponent * ((V.relIndex U : ℂ) * stableCard g)) := by
  intro U V
  have hdu : P.Matching dt du := ⟨i, hi, hmap⟩
  have hv := model_volumes (J := P.J.group) (K := P.K.group) i M N dt du hmap
  let A := ha.choose
  let B := ha.choose_spec.choose
  have hab := ha.choose_spec.choose_spec
  refine ⟨hv.1, hv.2.1, A, B, hab.1, ?_⟩
  intro fa fb
  have hfin := @hab.2 fa fb
  have h := hfin.choose
  have g := hfin.choose_spec.choose
  have hm := hfin.choose_spec.choose_spec
  refine ⟨h, g, ((ordinaryKostant P).1.2.2 M L ρ hρ A).2 h,
    ((ordinaryKostant P).2.2.2 N L ρ hρ B).2 g, fun e => ?_⟩
  refine (hm dt du hdu e).trans ?_
  refine forall_congr' fun ξ => forall_congr' fun _ => ?_
  with_reducible_and_instances
    exact hv.2.2 (A.weighted h ξ) (stableCard g) ((Nat.card P.k : ℂ) ^ P.exponent)

end

set_option maxHeartbeats 1600000 in
/-- Express both model volumes as indices times the same nonzero mass. -/
theorem ordinaryMassCriterion : OrdinaryMassCriterionStatement.{u,i,y} := by
  intro P
  obtain ⟨dt, du, hd, hu, i, hi, hmap⟩ := matching_pair P
  have hf := LocalGalois.SepClosed.absoluteResidueHom_surjective P.F
    (SeparableClosure P.F) (Galois.FiniteField.geometricFrobenius 𝓀[P.F])
  have hc := ordinaryCosetMass P hf.choose hf.choose_spec
  refine ⟨i, hi, hf.choose, hf.choose_spec, hc.choose, ?_⟩
  intro M N _ _ _ _ hM hN
  have hs := (ordinaryKostant P).1
  have ht := (ordinaryKostant P).2
  have := hs.1.smooth
  have := ht.1.smooth
  have : ConnectedSpace (integralSpecialFibre P.F P.s.model.group).X.left :=
    (hs.1.isConnectedReductive_baseChange _).connectedSpace
  have : ConnectedSpace (integralSpecialFibre P.F P.t.model.group).X.left :=
    (ht.1.isConnectedReductive_baseChange _).connectedSpace
  have ha := hc.choose_spec M N hM hN
  with_reducible_and_instances exact compare_indices P dt du i hi hmap ha

end Langlands.Ngo
