import Langlands.Geometry.Manifold.LinearLieGroup.ConjugationJacobian
import Langlands.Representation.RealReductive.CartanConjugationFormula
import Langlands.Representation.RealReductive.ParabolicDiscriminant
import Langlands.Representation.RealReductive.ParabolicInducingSlice
import Langlands.Representation.RealReductive.RegularHaar

/-! # Ambient regular elements in a Levi subgroup -/

noncomputable section

open Filter Function LinearMap MeasureTheory MeasureTheory.Measure Module Set Topology

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup

open private leviRegularExp toUnits_leviRegularExp from
  Langlands.Representation.RealReductive.ParabolicNilradicalLangMap

open private leviLieInclusion leviNilradicalDecomposition_apply adjointDifference_decomposition
  charpoly_nilradicalLangLinear_cartan_inv nilradicalLangLinear_inv
  eventually_det_nilradicalLangLinear_mul_pow_ne_zero from
  Langlands.Representation.RealReductive.ParabolicDiscriminant

open private adjoint_eq_one_of_mem_splitComponent from
  Langlands.Representation.RealReductive.RegularHaar

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

private theorem dense_regular_range (hR : R.IsConnectedRealPoints) :
    Dense {g : R.toUnits.range | R.IsRegular (R.rangeEquiv.symm g)} := by
  let Z := R.toUnits.range
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  let : LocallyCompactSpace Z := R.isExpLieAlgebra.locallyCompactSpace
  let μ : Measure Z := haar
  have : IsHaarMeasure μ := by dsimp only [μ]; infer_instance
  let p := R.weylDiscriminantNumerator
  have hp : AnalyticOnNhd ℝ p.val univ :=
    analyticOnNhd_comp_of_mem_polynomialFunctions analyticOnNhd_id p.property
  have hn (g : Z) : ∃ x ∈ connectedComponent g, p.val (x : Aˣ) ≠ 0 := by
    obtain ⟨x, hx, hr⟩ := R.exists_isRegular_mem_connectedComponent hR (R.rangeEquiv.symm g)
    refine ⟨R.rangeEquiv x, ?_, ?_⟩
    · have h := R.rangeEquiv.continuous.image_connectedComponent_subset (R.rangeEquiv.symm g)
        (mem_image_of_mem R.rangeEquiv hx)
      change R.rangeEquiv x ∈ connectedComponent (R.rangeEquiv (R.rangeEquiv.symm g)) at h
      rwa [R.rangeEquiv.apply_symm_apply] at h
    · exact (R.isRegular_iff_weylDiscriminantNumerator_ne_zero x).mp hr
  refine dense_of_ae (μ := μ) ((R.isExpLieAlgebra.ae_ne_zero_of_analytic μ hp hn).mono ?_)
  intro g hg
  apply (R.isRegular_iff_weylDiscriminantNumerator_ne_zero _).mpr
  rwa [R.toUnits_rangeEquiv_symm]

/-- The projection onto the Levi Lie algebra along the nilradical and its dagger image. -/
def leviLieProjection : Module.End ℝ R.lieAlgebra :=
  P.leviNilradicalDecomposition.conj
    ((0 : Module.End ℝ P.nilradical).prodMap
      ((LinearMap.id : Module.End ℝ P.leviGroup.lieAlgebra).prodMap
        (0 : Module.End ℝ P.nilradical)))

private theorem leviLieProjection_apply (X : R.lieAlgebra) :
    P.leviLieProjection X = leviLieInclusion P (P.leviNilradicalDecomposition.symm X).2.1 := by
  rw [leviLieProjection, LinearEquiv.conj_apply_apply]
  simp [leviNilradicalDecomposition_apply P]

private theorem det_leftJacobian_leviConjugation_zero {d : ℕ}
    (b : Basis (Fin d) ℝ R.lieAlgebra) (z : P.leviSubgroup) :
    (leftJacobian b
      (R.isExpLieAlgebra.conjugationChart b P.leviLieProjection (R.rangeEquiv (z : G))) 0).det =
      LinearMap.det (P.nilradicalLangLinear z) * LinearMap.det (P.nilradicalLangLinear z⁻¹) := by
  let h := R.isExpLieAlgebra
  let p := P.leviLieProjection
  let q := R.rangeEquiv (z : G)
  let X := ambientCLM (sliceX b p)
  let Y := ambientCLM (sliceY b p)
  let T := R.adjointDifference ((z⁻¹ : P.leviSubgroup) : G) ∘ₗ (LinearMap.id - p) + p
  have dX := differentiableAt_expUnit_comp X 0
  have dY := differentiableAt_expUnit_comp Y 0
  have dXi : DifferentiableAt ℝ (fun w => (((expUnit A (X w))⁻¹ : Aˣ) : A)) 0 := by
    simp only [coe_expUnit_inv]
    exact differentiableAt_expUnit_comp (-X) 0
  have dq : DifferentiableAt ℝ (fun _ : Fin d → ℝ => ((q : Aˣ) : A)) 0 :=
    differentiableAt_const _
  have dqY : DifferentiableAt ℝ (fun w => (((q : Aˣ) * expUnit A (Y w) : Aˣ) : A)) 0 := by
    simp only [Units.val_mul]
    exact dq.mul dY
  have dXqY : DifferentiableAt ℝ
      (fun w => ((expUnit A (X w) * ((q : Aˣ) * expUnit A (Y w)) : Aˣ) : A)) 0 := by
    simp only [Units.val_mul] at dqY ⊢
    exact dX.mul dqY
  have h0 : expUnit A 0 = 1 := Units.ext (by simp)
  have hD (x : Fin d → ℝ) :
      leftDeriv (fun w => (h.conjugationChart b p q w : Aˣ)) 0 x =
        ((T (b.equivFun.symm x) : R.lieAlgebra) : A) := by
    rw [h.coe_conjugationChart]
    change leftDeriv (fun w => expUnit A (X w) * ((q : Aˣ) * expUnit A (Y w)) *
      (expUnit A (X w))⁻¹) 0 x = _
    rw [leftDeriv_mul dXqY dXi, leftDeriv_mul dX dqY, leftDeriv_mul dq dY, leftDeriv_inv dX,
      leftDeriv_const, leftDeriv_expUnit_comp_zero, leftDeriv_expUnit_comp_zero]
    let V := b.equivFun.symm x
    have hTval : ((T V : R.lieAlgebra) : A) =
        (((q : Aˣ)⁻¹ : Aˣ) : A) * X x * ((q : Aˣ) : A) - X x + Y x := by
      change ((R.adjoint ((z⁻¹ : P.leviSubgroup) : G) ((LinearMap.id - p : Module.End ℝ R.lieAlgebra) V) :
        R.lieAlgebra) : A) - X x + Y x = _
      rw [R.coe_adjoint_apply, Subgroup.coe_inv, map_inv, inv_inv]
      rfl
    rw [hTval]
    simp only [map_zero, h0, mul_one, inv_one, Units.val_one, one_mul, _root_.zero_apply, zero_add]
    abel
  change (leftJacobian b (h.conjugationChart b p q) 0).det = _
  rw [det_leftJacobian_of_eq b T hD]
  let e := P.leviNilradicalDecomposition
  let O := P.nilradicalLangLinear (P.leviGroup.cartan z⁻¹)⁻¹
  have hdec : R.adjointDifference ((z⁻¹ : P.leviSubgroup) : G) =
      e.conj ((P.nilradicalLangLinear z).prodMap ((P.leviGroup.adjointDifference z⁻¹).prodMap O)) := by
    simpa only [e, O, inv_inv] using (adjointDifference_decomposition P z⁻¹).symm
  have hT : T = e.conj ((P.nilradicalLangLinear z).prodMap
      ((LinearMap.id : Module.End ℝ P.leviGroup.lieAlgebra).prodMap O)) := by
    ext V : 1
    obtain ⟨⟨U, L, W⟩, rfl⟩ := e.surjective V
    change T (e (U, L, W)) = _
    have hp : p (e (U, L, W)) = e (0, L, 0) := by
      change (e.conj _) (e (U, L, W)) = _
      simp [LinearEquiv.conj_apply_apply]
    have htrans : e.symm (e (U, L, W) - e (0, L, 0)) = (U, 0, W) := by
      rw [map_sub, e.symm_apply_apply, e.symm_apply_apply]
      simp
    simp only [T, LinearMap.add_apply, LinearMap.comp_apply, hdec, LinearEquiv.conj_apply_apply,
      LinearMap.sub_apply, LinearMap.id_apply, hp, htrans, ← e.map_add, e.symm_apply_apply,
      LinearMap.prodMap_apply, Prod.add_def, map_zero, zero_add, add_zero]
  rw [hT, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap,
    LinearMap.det_prodMap, LinearMap.det_id,
    one_mul, LinearMap.det_eq_sign_charpoly_coeff (f := O),
    show O.charpoly = (P.nilradicalLangLinear z⁻¹).charpoly from
      charpoly_nilradicalLangLinear_cartan_inv P z⁻¹,
    ← LinearMap.det_eq_sign_charpoly_coeff]

private theorem exists_transverse_levi_mem_connectedComponent (z : P.leviSubgroup) :
    ∃ w ∈ connectedComponent z, LinearMap.det (P.nilradicalLangLinear w) ≠ 0 ∧
      LinearMap.det (P.nilradicalLangLinear w⁻¹) ≠ 0 := by
  obtain ⟨m, hm⟩ := (eventually_det_nilradicalLangLinear_mul_pow_ne_zero P z).exists
  let a := leviRegularExp P
  let w := z * a ^ m
  have ha : a ∈ connectedComponent (1 : P.leviSubgroup) := by
    let H : P.leviGroup.lieAlgebra :=
      ⟨P.regular, P.mem_leviGroup_lieAlgebra.mpr (P.splitPart_le_leviLie P.regular_mem)⟩
    have he : P.leviGroup.exp H = a := by
      apply Subtype.ext
      apply R.toUnits_injective
      rw [← P.leviGroup_toUnits_apply, P.leviGroup.toUnits_exp, toUnits_leviRegularExp]
      rfl
    rw [← he]
    exact P.leviGroup.exp_mem_connectedComponent_one H
  have hpow (n : ℕ) : a ^ n ∈ connectedComponent (1 : P.leviSubgroup) := by
    induction n with
    | zero => simpa only [pow_zero] using (mem_connectedComponent (x := (1 : P.leviSubgroup)))
    | succ n ih => rw [pow_succ]; exact mul_mem_connectedComponent_one ih ha
  refine ⟨w, ?_, hm, ?_⟩
  · have h := (continuous_const_mul z).image_connectedComponent_subset (1 : P.leviSubgroup)
      (mem_image_of_mem (z * ·) (hpow m))
    simpa [w] using h
  · rw [nilradicalLangLinear_inv P w, LinearMap.det_comp,
      ← neg_one_smul ℝ (P.nilradicalLeviAd w).toLinearMap, LinearMap.det_smul,
      ← LinearEquiv.coe_det]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Units.ne_zero _)) hm

/-- Every connected component of the Levi subgroup contains an ambient regular element. -/
theorem exists_isRegular_mem_levi_connectedComponent (hR : R.IsConnectedRealPoints)
    (z : P.leviSubgroup) : ∃ x ∈ connectedComponent z, R.IsRegular (x : G) := by
  obtain ⟨w, hw, hN, hNinv⟩ := P.exists_transverse_levi_mem_connectedComponent z
  let b := Module.finBasis ℝ R.lieAlgebra
  let h := R.isExpLieAlgebra
  let p := P.leviLieProjection
  let q := R.rangeEquiv (w : G)
  have hdet : (leftJacobian b (h.conjugationChart b p q) 0).det ≠ 0 := by
    rw [P.det_leftJacobian_leviConjugation_zero]
    exact mul_ne_zero hN hNinv
  obtain ⟨e, h0, he⟩ := h.exists_openPartialHomeomorph_of_det_ne_zero b
    (h.contDiff_val_conjugationChart b p q) hdet
  obtain ⟨r, hr, hreg⟩ := (dense_regular_range hR).inter_open_nonempty e.target e.open_target
    ⟨e 0, e.map_source h0⟩
  let v := e.symm r
  have hv : h.conjugationChart b p q v = r := (he (e.map_target hr)).symm.trans (e.right_inv hr)
  let Y := (P.leviNilradicalDecomposition.symm (b.equivFun.symm v)).2.1
  let y := P.leviGroup.exp Y
  have hY : h.expG (sliceY b p v) = R.rangeEquiv (y : G) := by
    apply Subtype.ext
    rw [h.coe_expG_eq, R.coe_rangeEquiv, ← P.leviGroup_toUnits_apply, P.leviGroup.toUnits_exp]
    change expUnit A ((P.leviLieProjection (b.equivFun.symm v) : R.lieAlgebra) : A) = _
    rw [P.leviLieProjection_apply]
    rfl
  have hx : w * y ∈ connectedComponent w := by
    have hmem := P.leviGroup.exp_mem_connectedComponent_one Y
    simpa [y] using (continuous_const_mul w).image_connectedComponent_subset
      (1 : P.leviSubgroup) (mem_image_of_mem (w * ·) hmem)
  refine ⟨w * y, connectedComponent_eq hw ▸ hx, ?_⟩
  let a := h.expG (sliceX b p v)
  have hr' : r = a * R.rangeEquiv ((w : G) * (y : G)) * a⁻¹ := by
    rw [← hv, IsExpLieAlgebra.conjugationChart, hY, h.expG_neg, map_mul]
  change R.IsRegular (R.rangeEquiv.symm r) at hreg
  rw [hr', map_mul, map_mul, map_inv, R.rangeEquiv.symm_apply_apply] at hreg
  exact (R.isRegular_conjugate_iff _ _).mp hreg

/-- Every connected component of the Levi slice contains an ambient regular element. -/
theorem exists_isRegular_mem_leviSlice_connectedComponent (hR : R.IsConnectedRealPoints)
    (z : P.leviSlice) : ∃ x ∈ connectedComponent z, R.IsRegular ((x : R.zeroGroup) : G) := by
  obtain ⟨e, he⟩ := ((splitComponentProduct A G R).2.2
    (connectedRealPointsInnerType A G R hR)).1.2
  have hs : R.splitComponent ≤ P.leviSubgroup := by
    intro a ha
    obtain ⟨X, hX, rfl⟩ := R.mem_splitComponent.mp ha
    refine P.mem_leviSubgroup.mpr fun H hH => ?_
    have hc := (R.commute_of_mem_lieSplitComponent hX (⟨H, P.splitPart_le hH⟩ : R.lieAlgebra)).exp_left
    rw [← R.coe_toUnits_exp] at hc
    rw [R.ad_apply, hc.eq, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have he' (l : P.leviSubgroup) :
      ((e.symm (l : G)).1 : G) * ((e.symm (l : G)).2 : G) = (l : G) :=
    (he (e.symm (l : G))).symm.trans (e.apply_symm_apply (l : G))
  let F (l : P.leviSubgroup) : P.leviSlice :=
    ⟨(e.symm (l : G)).1, by
      change ((e.symm (l : G)).1 : G) ∈ P.leviSubgroup
      rw [eq_mul_inv_iff_mul_eq.mpr (he' l)]
      exact P.leviSubgroup.mul_mem l.property
        (P.leviSubgroup.inv_mem (hs (e.symm (l : G)).2.property))⟩
  have hF : Continuous F :=
    (continuous_fst.comp (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _
  let zL : P.leviSubgroup := ⟨(z : R.zeroGroup), z.property⟩
  have hFz : F zL = z := by
    have hz : e ((z : R.zeroGroup), 1) = ((z : R.zeroGroup) : G) := by simp [he]
    apply Subtype.ext
    change (e.symm ((z : R.zeroGroup) : G)).1 = z.val
    rw [← hz, e.symm_apply_apply]
  obtain ⟨l, hl, hr⟩ := P.exists_isRegular_mem_levi_connectedComponent hR zL
  refine ⟨F l, hFz ▸ hF.image_connectedComponent_subset zL (mem_image_of_mem F hl), ?_⟩
  have ha : R.adjoint (l : G) = R.adjoint ((F l : R.zeroGroup) : G) := by
    calc
      R.adjoint (l : G) = R.adjoint (((e.symm (l : G)).1 : G) * ((e.symm (l : G)).2 : G)) :=
        congrArg R.adjoint (he' l).symm
      _ = R.adjoint ((F l : R.zeroGroup) : G) := by
        rw [map_mul, adjoint_eq_one_of_mem_splitComponent R (e.symm (l : G)).2.property, mul_one]
  simpa only [RealReductiveGroup.IsRegular, RealReductiveGroup.weylDiscriminant,
    RealReductiveGroup.weylDiscriminantCoefficients, ha] using hr

/-- On the Levi slice, ambient regular elements have full Haar measure. -/
theorem ae_isRegular_leviSlice (hR : R.IsConnectedRealPoints) [MeasurableSpace P.leviSlice]
    [BorelSpace P.leviSlice] (μ : Measure P.leviSlice) [IsHaarMeasure μ] :
    ∀ᵐ z : P.leviSlice ∂μ, R.IsRegular ((z : R.zeroGroup) : G) := by
  let f := R.zeroGroupToUnits.comp P.leviSlice.subtype
  have hf : IsClosedEmbedding f :=
    R.isClosedEmbedding_zeroGroupToUnits.comp P.isClosed_leviSlice.isClosedEmbedding_subtypeVal
  let Z := f.range
  let e : P.leviSlice ≃ₜ* Z := rangeHomeomorph hf
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  have hZ : IsClosed (Z : Set Aˣ) := hf.isClosed_range
  have : IsHaarMeasure (μ.map e) := e.isHaarMeasure_map μ
  let p := R.weylDiscriminantNumerator
  have hp : AnalyticOnNhd ℝ p.val univ :=
    analyticOnNhd_comp_of_mem_polynomialFunctions analyticOnNhd_id p.property
  have hne (z : Z) : ∃ x ∈ connectedComponent z, p.val (x : Aˣ) ≠ 0 := by
    obtain ⟨x, hx, hr⟩ := P.exists_isRegular_mem_leviSlice_connectedComponent hR (e.symm z)
    refine ⟨e x, ?_, (R.isRegular_iff_weylDiscriminantNumerator_ne_zero _).mp hr⟩
    have h := e.continuous.image_connectedComponent_subset (e.symm z) (mem_image_of_mem e hx)
    change e x ∈ connectedComponent (e (e.symm z)) at h
    rwa [e.apply_symm_apply] at h
  have hae := (isExpLieAlgebra_of_isClosed Z hZ).ae_ne_zero_of_analytic (μ.map e) hp hne
  filter_upwards [ae_of_ae_map e.continuous.measurable.aemeasurable hae] with z hz
  exact (R.isRegular_iff_weylDiscriminantNumerator_ne_zero _).mpr hz

end Langlands.RealReductive.ParabolicPair
