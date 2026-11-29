import Langlands.Automorphic.GroupSchemePositiveQuotientSmoothnessStatement
import Langlands.Global.AdelicCentralLogParameter
import Langlands.Global.InfiniteAdelicRestrictionSmooth

/-! # Comparison of adelic pullback smoothness and norm-one fibre smoothness -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.Global.AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme

/-- The projection is smooth into the embedded norm-one manifold, and the two
smoothness conditions are equivalent along the actual finite fibres. -/
theorem groupSchemePositiveQuotientSmoothness :
    GroupSchemePositiveQuotientSmoothnessStatement.{u} := by
  intro F _ _ G _ d m hsmooth A T i hi _ I _ e hc
  classical
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := A.chartedSpace
  let := smoothLieGroup F G hsmooth
  let p := normOneProjection F G T i hi I e hc
  have hT : IsSplitTorus T.toGrp := ⟨I, inferInstance, ⟨e⟩⟩
  have hfinite (a : InfiniteAdelicGroupPoints F G) : finite F G (p (ofInfinite F G a)) = 1 := by
    simp only [p, normOneProjection_apply, normOneFactor_val, map_mul, map_inv,
      RepresentationGrowth.finite_positivePointMap F T i hT, finite_ofInfinite, inv_one, one_mul]
  have hinfinite (a : InfiniteAdelicGroupPoints F G) :
      ofInfinite F G (infinite F G (p (ofInfinite F G a))) = (p (ofInfinite F G a)).val := by
    rw [ofInfinite_eq_pair, ← hfinite a, pair_projections]
  let pInf (a : InfiniteAdelicGroupPoints F G) : infiniteNormOneSubgroup F G :=
    ⟨infinite F G (p (ofInfinite F G a)), by
      change ofInfinite F G (infinite F G (p (ofInfinite F G a))) ∈ normOneSubgroup F G
      rw [hinfinite]
      exact (p (ofInfinite F G a)).property⟩
  have hpInf (a : InfiniteAdelicGroupPoints F G) :
      infiniteNormOneInclusion F G (pInf a) = p (ofInfinite F G a) :=
    Subtype.ext (hinfinite a)
  have hs : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, Fin m → ℝ) ∞ pInf := by
    let r := Fintype.card I
    let σ : ULift.{u} (Fin r) ≃ I := Equiv.ulift.trans (Fintype.equivFin I).symm
    let e' : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift.{u} (Fin r)) :=
      e ≪≫ LocalSplitCell.exponentEquivGroupIso _ (LinearEquiv.funCongrLeft ℤ ℤ σ)
    let p' := normOneProjection F G T i hi _ e' hc
    have hp (g : AdelicGroupPoints F G) : p g = p' g := by
      conv_lhs => rw [← positivePointMap_mul_normOneFactor F G T i hi _ e' g]
      rw [map_mul p, normOneProjection_positivePointMap, normOneProjection_normOne]
      exact one_mul _
    let ℓ (a : InfiniteAdelicGroupPoints F G) :=
      (restrictionLogEquiv F G T i hi).symm (characterLogHom F G (ofInfinite F G a))
    let t (a : InfiniteAdelicGroupPoints F G) (j : ULift.{u} (Fin r)) : ℝ :=
      (ℓ a).toAdd (coordinateCharacter F _ T e' j) / (Module.finrank ℚ F : ℝ)
    have ht : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ULift.{u} (Fin r) → ℝ) ∞ t := by
      apply contMDiff_pi_module_iff.mpr
      intro j
      let ψ := coordinateCharacter F _ T e' j
      let χ := characterIndexLift F G T.toGrp i hi ψ
      have hχ : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℝ) ∞
          (fun a => characterLog F G (ofInfinite F G a) χ) :=
        contMDiff_log_characterNorm_ofInfinite χ.toMul
          ((contMDiff_iff_coordinateSmooth F G 𝓘(ℝ, smoothModel F d) hsmooth id).mp contMDiff_id)
      refine (((contMDiff_const (c := ((characterRestrict i).range.index : ℝ)⁻¹)).mul
        hχ).div_const (Module.finrank ℚ F : ℝ)).congr fun a => ?_
      change realCharacterDualExtend F G T.toGrp i hi
        (characterLog F G (ofInfinite F G a)) ψ / (Module.finrank ℚ F : ℝ) = _
      simp only [realCharacterDualExtend_apply, Pi.mul_apply, χ]
    have hpos : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, smoothModel F d) ∞
        (fun a => infinite F G (logarithmicPoint F G T i e' (t a))) :=
      (contMDiff_infinite_logarithmicPoint F G T i e' hsmooth).comp ht
    have hambient : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, smoothModel F d) ∞
        (fun a => (pInf a).val) := by
      refine (hpos.inv.mul contMDiff_id).congr fun a => ?_
      symm
      change _ = infinite F G (p (ofInfinite F G a))
      rw [hp, normOneProjection_apply, normOneFactor_val, map_mul, map_inv, infinite_ofInfinite]
      rfl
    exact (ContMDiff.iff_comp_isImmersion A.immersion).mpr
      ⟨hambient.continuous.subtype_mk _, hambient⟩
  have hplot (g : InfiniteAdelicGroupPoints F G → ℂ) :
      g ∈ InfinitePlotSmoothFunctions F G ↔ ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞ g :=
    isPlotSmooth_iff_contMDiff F G hsmooth g
  refine ⟨pInf, hpInf, hs, fun f => ⟨?_, ?_⟩⟩
  · intro h x
    have hb := (hplot _).mp (h (finite F G x))
    have htranslate : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, smoothModel F d) ∞
        (fun a : infiniteNormOneSubgroup F G => infinite F G x * a.val) :=
      contMDiff_const.mul A.immersion.contMDiff
    refine (hb.comp htranslate).congr fun a => ?_
    symm
    change f (p (pair F G (infinite F G x * a.val) (finite F G x))) =
      f (x * infiniteNormOneInclusion F G a)
    have hx : pair F G (infinite F G x * a.val) (finite F G x) =
        ((x * infiniteNormOneInclusion F G a : normOneSubgroup F G) : AdelicGroupPoints F G) := by
      change _ = x.val * ofInfinite F G a
      conv_rhs => rw [← pair_projections F G x.val, ofInfinite_eq_pair, pair_mul, mul_one]
    rw [hx, normOneProjection_normOne]
  · intro h b
    apply (hplot _).mpr
    refine ((h (p (ofFinite F G b))).comp hs).congr fun a => ?_
    symm
    change f (p (ofFinite F G b) * infiniteNormOneInclusion F G (pInf a)) =
      f (p (pair F G a b))
    rw [hpInf, ← map_mul p, ofFinite_eq_pair, ofInfinite_eq_pair, pair_mul, one_mul, mul_one]

end Langlands.Automorphic.GroupSchemeFunctions
