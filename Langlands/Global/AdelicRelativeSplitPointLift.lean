import Langlands.Global.AdelicRelativeTruncationSplitOrbit
import Langlands.Global.AdelicIntrinsicParabolicHalfModulus
import Langlands.Global.AdelicParabolicChartTorus
import Langlands.Global.AdelicRelativeParabolicDensity

/-! # Relative split points as points of the positive split component

Let `R ⊆ Q` be standard parabolic subgroups and `b` a point of the relative positive split
component `A_R^Q` of the parabolic subgroup `R ∩ M_Q` of `M_Q` (the positive points of the split
component of `R ∩ M_Q` with norm one in `M_Q`). The image of `b` in `G(𝔸)` is the image of a point
`x_b` of the positive split component `A_R` of `R`, and
`δ_R(x_b) = δ_{R ∩ M_Q}(b)`: the modular character of `Q` is trivial on `M_Q(𝔸)¹`
(`StandardParabolicFamily.exists_positiveSplitComponent_relativeSplitPoint`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus AdelicGroupPoints.ParabolicIwasawaMeasure

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν

/-- **Points of the positive split component with a given logarithm.** For a real cocharacter
`v ∈ 𝔞_R` (annihilated by the simple roots of `M_R`) there are a point `a` of the positive split
component `A_R` and a positive point `t` of the maximal split torus with the same image in
`G(𝔸)`, the logarithm of `t` being the functional of `v`. -/
theorem exists_positiveSplitComponent_of_mem_rootAnnihilator (R : Idx) {v : V fam.T}
    (hv : v ∈ rootAnnihilator fam.T R.1) :
    ∃ (a : fam.positiveSplitComponent R) (t : intrinsicSubgroup F fam.T),
      map F (fam.P R) G (fam.p R) a.val = map F fam.T.toGrp G fam.i t.val ∧
      characterLog F fam.T.toGrp t.val = cocharacterFunctional v := by
  have hc := fam.isCompatible R
  have : IsAffineHom (fam.M R).X.hom := hc.levi.isConnectedReductive.isAffineHom
  have hjc : IsClosedSubgroup (fam.l R ≫ fam.p R) :=
    hc.levi.isClosedSubgroup.comp hc.parabolic.isClosedSubgroup
  let : IsClosedImmersion (fam.l R ≫ fam.p R).hom.hom.left := hjc
  have hrep : (standardLevi fam.i fam.ν R.1).IsRepresentedBy (fam.l R ≫ fam.p R) :=
    ⟨Over.mono_of_mono_left _, hc.levi_eq⟩
  obtain ⟨_, f, hf, _, _, hrange, _⟩ :=
    (standardLeviCentralDirections.2 F G fam.connectedReductive fam.T fam.i fam.maximalSplit fam.ν
      fam.generic R.1 R.2 (fam.M R) (fam.l R ≫ fam.p R) hjc hrep).2 (fam.A R) (fam.a R)
      hc.splitComponent
  have hA : IsSplitTorus (fam.A R).toGrp := hc.splitComponent.1.1.1
  rw [← hrange] at hv
  obtain ⟨w, rfl⟩ := hv
  obtain ⟨a', ha', hlog⟩ := exists_characterLog_eq hA (cocharacterFunctional w)
  refine ⟨⟨map F (fam.A R).toGrp (fam.P R) (fam.a R ≫ fam.l R) a', a', ha', rfl⟩,
    ⟨map F (fam.A R).toGrp fam.T.toGrp (CommGroupScheme.groupHom f) a',
      map_intrinsicSubgroup_le F (fam.A R) fam.T f ⟨a', ha', rfl⟩⟩, ?_, ?_⟩
  · change map F (fam.P R) G (fam.p R) (map F (fam.A R).toGrp (fam.P R) (fam.a R ≫ fam.l R) a') =
      map F fam.T.toGrp G fam.i (map F (fam.A R).toGrp fam.T.toGrp (CommGroupScheme.groupHom f) a')
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, hf, Category.assoc]
  · change characterLog F fam.T.toGrp
      (map F (fam.A R).toGrp fam.T.toGrp (CommGroupScheme.groupHom f) a') = _
    rw [characterLog_map, hlog, PositiveRealTorus.cocharacterFunctional_cocharacterMapReal]

variable {I Q : StandardIndex F G fam.i fam.ν} (hIQ : I ≤ Q)

local instance outerLeviAffineHom' : IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom

local notation "low" => fam.intrinsicStandardFamily Q
local notation "L" => fam.intrinsicStandardIndex Q I hIQ

set_option maxHeartbeats 1600000 in
/-- **Relative split points lie in the positive split component.** Let `I ≤ Q` and let `b` be a
point of the relative positive split component of the parabolic subgroup `P_I ∩ M_Q` of `M_Q`,
with coroot coordinates `y`. There are a point `x_b` of the positive split component `A_I` and a
positive point `t` of the maximal split torus such that

* `x_b`, `b` and `t` have the same image in `G(𝔸)`;
* the logarithm of `t` is the functional of the relative split vector `v(y) = ∑_α y_α α̌`, which
  lies in `𝔞_I`;
* `|x_b^{ρ_I}|² δ_{P_I ∩ M_Q}(b)^{-1} = 1`: `ρ_I = ρ_Q + ρ_{P_I ∩ M_Q}` at these points
  (`nestedIntrinsicHalfModulus`) and `ρ_Q` is trivial on `M_Q(𝔸)¹`. -/
theorem exists_positiveSplitComponent_relativeSplitPoint
    (b : relativePositiveSubgroup ((low).l L ≫ (low).p L) ((low).a L)) :
    ∃ (xb : fam.positiveSplitComponent I) (t : intrinsicSubgroup F fam.T),
      map F (fam.P I) G (fam.p I) xb.val =
        map F (fam.M Q) G (fam.l Q ≫ fam.p Q)
          (map F ((low).M L) (fam.M Q) ((low).l L ≫ (low).p L)
            (positivePointMap F ((low).M L) ((low).A L) ((low).a L) b.val)) ∧
      map F (fam.P I) G (fam.p I) xb.val = map F fam.T.toGrp G fam.i t.val ∧
      characterLog F fam.T.toGrp t.val = cocharacterFunctional
        ((low).relativeSplitVector L ((low).relativeSplitCoordinatesEquiv L b)) ∧
      (low).relativeSplitVector L ((low).relativeSplitCoordinatesEquiv L b) ∈
        rootAnnihilator fam.T I.val ∧
      ‖fam.halfModulus I xb.val‖ ^ 2 * inverseModulus ((low).l L)
        (positivePointMap F ((low).M L) ((low).A L) ((low).a L) b.val) = 1 := by
  classical
  have : IsAffineHom ((low).M L).X.hom :=
    ((low).isCompatible L).levi.isConnectedReductive.isAffineHom
  set vb : V fam.T := (low).relativeSplitVector L ((low).relativeSplitCoordinatesEquiv L b)
    with hvb
  -- the torus point of `b`
  obtain ⟨t, ht, htlog⟩ :=
    (low).exists_torusPoint_relativeSplitAdelicPoint L ((low).relativeSplitCoordinatesEquiv L b)
  have hb : (low).relativeSplitAdelicPoint L ((low).relativeSplitCoordinatesEquiv L b) =
      map F ((low).M L) (fam.M Q) ((low).l L ≫ (low).p L)
        (positivePointMap F ((low).M L) ((low).A L) ((low).a L) b.val) := by
    unfold relativeSplitAdelicPoint
    rw [Homeomorph.symm_apply_apply]
  have hbt : map F (fam.M Q) G (fam.l Q ≫ fam.p Q)
      (map F ((low).M L) (fam.M Q) ((low).l L ≫ (low).p L)
        (positivePointMap F ((low).M L) ((low).A L) ((low).a L) b.val)) =
      map F fam.T.toGrp G fam.i t.val := by
    rw [← hb, ht, ← map_comp_apply_of_hom]
    exact congrArg (fun f => map F fam.T.toGrp G f t.val) (fam.torus_comp Q)
  have hmem : vb ∈ rootAnnihilator fam.T I.val :=
    (mem_rootAnnihilator _ _).mpr fun β hβ => (low).eval_relativeSplitVector L hβ _
  -- the point of the positive split component
  obtain ⟨xb, t', hxt', ht'log⟩ := fam.exists_positiveSplitComponent_of_mem_rootAnnihilator I hmem
  have htt : t'.val = t.val :=
    eq_of_characterLog_eq fam.maximalSplit.isSplitSubtorus.1 t'.property t.property
      (ht'log.trans htlog.symm)
  have hxt : map F (fam.P I) G (fam.p I) xb.val = map F fam.T.toGrp G fam.i t.val := by
    rw [hxt', htt]
  have hxb := hxt.trans hbt.symm
  refine ⟨xb, t, hxb, hxt, htlog, hmem, ?_⟩
  -- the moduli
  set m := map F ((low).M L) (fam.M Q) ((low).l L ≫ (low).p L)
    (positivePointMap F ((low).M L) ((low).A L) ((low).a L) b.val) with hm
  set z := map F ((low).M L) ((low).P L) ((low).l L)
    (positivePointMap F ((low).M L) ((low).A L) ((low).a L) b.val) with hz
  have hm1 : m ∈ normOneSubgroup F (fam.M Q) := b.property
  have hnest := fam.nestedIntrinsicHalfModulus hIQ xb.val (map F (fam.M Q) (fam.P Q) (fam.l Q) m) z
    (hxb.trans (InducedInnerProductIntegrable.map_comp_apply (fam.l Q) (fam.p Q) m))
    (hxb.trans (congrArg (map F (fam.M Q) G (fam.l Q ≫ fam.p Q))
      (InducedInnerProductIntegrable.map_comp_apply ((low).l L) ((low).p L) _)))
  have hQ1 : fam.halfModulus Q (map F (fam.M Q) (fam.P Q) (fam.l Q) m) = 1 :=
    InducedInnerProductIntegrable.parameterPower_map_of_mem_normOne _ _ hm1
  rw [hQ1, one_mul] at hnest
  have hpar : modulusParameter F ((low).P L) =
      (2 : ℂ) • halfModulusParameter F ((low).P L) := by
    rw [modulusParameter, halfModulusParameter, TensorProduct.smul_tmul', smul_eq_mul]
    norm_num
  have hinv := (low).inv_norm_halfModulus_sq L z
  have hne : (low).halfModulus L z ≠ 0 := Complex.exp_ne_zero _
  have hpos : 0 < ‖(low).halfModulus L z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
  have hI : inverseModulus ((low).l L)
      (positivePointMap F ((low).M L) ((low).A L) ((low).a L) b.val) =
      (‖(low).halfModulus L z‖ ^ 2)⁻¹ := by
    unfold inverseModulus
    rw [hpar, ← hz, ← hinv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  rw [hI, hnest]
  exact mul_inv_cancel₀ hpos.ne'

end Langlands.Global.StandardParabolicFamily
