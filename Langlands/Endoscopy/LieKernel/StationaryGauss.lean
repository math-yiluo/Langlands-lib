import Langlands.Endoscopy.LieKernel.StationaryQuadratic
import Langlands.Endoscopy.LieKernel.WeylConcrete

/-! # The stationary quadratic integral in the orbit measure -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.StationaryGauss

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation Theta
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances
open scoped ENNReal

universe u v w

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

section Transfer

variable {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [TopologicalSpace V] [IsModuleTopology F V]
  {W : Type w} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  [TopologicalSpace W] [IsModuleTopology F W] [MeasurableSpace W] [BorelSpace W]

/-- Transfer truncation along a linear equivalence and express the integral in the
self-dual measure for a fixed pairing on the integration space. -/
private theorem integral_equiv (ψ : UnitaryAdditiveCharacter F) (q : LinearMap.BilinForm F V)
    (hs : q.IsSymm) (hn : q.Nondegenerate) (e : W ≃ₗ[F] V) (B : LinearMap.BilinForm F W)
    (hBs : B.IsSymm) (hBn : B.Nondegenerate) (N : W → ℝ) (hN : Continuous N)
    (hsmul : ∀ (a : F) v, N (a • v) = LocalField.residueNormalizedAbsoluteValue F a * N v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : F) (r : ℝ), a ≠ 0 → 0 < r →
      C ≤ LocalField.residueNormalizedAbsoluteValue F a * r ^ 2 →
      ∀ L : AddSubgroup W, IsCompact (L : Set W) → IsOpen (L : Set W) →
      (∀ w, N w ≤ r → w ∈ L) →
      ∀ T : W ≃ₗ[F] W, (∀ v w, a * q (e v) (e w) = B v (T w)) →
      (∫ w in (L : Set W), phase ψ q a (e w) ∂pairingSelfDualMeasure ψ B) =
        (↑(Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (LinearEquiv.det T : F))) : ℂ)⁻¹ *
          weilIndex (phase ψ q a) := by
  let q' := q.comp e.toLinearMap e.toLinearMap
  have hs' : q'.IsSymm := ⟨fun x y => hs.eq (e x) (e y)⟩
  have hn' : q'.Nondegenerate := by
    constructor
    · intro x hx
      apply e.injective
      rw [map_zero]
      apply hn.1
      intro y
      obtain ⟨v, rfl⟩ := e.surjective y
      exact hx v
    · intro y hy
      apply e.injective
      rw [map_zero]
      apply hn.2
      intro x
      obtain ⟨v, rfl⟩ := e.surjective x
      exact hy v
  obtain ⟨C, hC, h⟩ := integral_subgroup ψ q' hs' hn' N hN hsmul
  refine ⟨C, hC, ?_⟩
  intro a r ha hr hcr L hLc hLo hL T hT
  have := IsModuleTopology.isTopologicalAddGroup F W
  have := locallyCompactSpace_of_finiteDimensional F W
  have := secondCountableTopology_of_finiteDimensional F W
  have := compactOpenExhaustion_of_finiteDimensional F W
  have := t2Space_of_finiteDimensional F W
  have := IsModuleTopology.isTopologicalAddGroup F V
  have := locallyCompactSpace_of_finiteDimensional F V
  have := secondCountableTopology_of_finiteDimensional F V
  have := compactOpenExhaustion_of_finiteDimensional F V
  have := t2Space_of_finiteDimensional F V
  let E : W ≃ₜ+ V := { e.toAddEquiv with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }
  have hw : weilIndex (phase ψ q' a) = weilIndex (phase ψ q a) :=
    weilIndex_comp_addEquiv (phase_character ψ q hs hn ha) E
  have hm := FourierProof.selfDualMeasure_change
    (isSelfDualBicharacter_pairingCharacter ψ hBs hBn)
    (phase_character ψ q' hs' hn' ha).isSelfDualBicharacter T (by
      intro x y
      rw [polar_phase ψ q' hs' a]
      exact congrArg ψ.complex (hT x y))
  have hd : 0 < Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
      (LinearEquiv.det T : F)) := Real.sqrt_pos.mpr (AbsoluteValue.pos _ (Units.ne_zero _))
  have hi := h a r ha hr hcr L hLc hLo hL
  rw [hm, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hd.le,
    Complex.real_smul, hw] at hi
  rw [← hi, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hd.ne')]
  rfl

end Transfer

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

private theorem hessian_equiv (B : Pairing G) {y z : Space G}
    (hy : Regular G y) (hz : Regular G z) (hzy : z ∈ Cartan G y)
    (q : LinearMap.BilinForm F (Space G ⧸ Cartan G y))
    (hq : ∀ h k : Space G, q ((Cartan G y).mkQ h) ((Cartan G y).mkQ k) =
      B.form ⁅h, z⁆ ⁅y, k⁆) {a : F} (hay : Regular G (a • y)) :
    let Q := LinearMap.range (LieAlgebra.ad F (Space G) y)
    ∃ T : Q ≃ₗ[F] Q, (LinearEquiv.det T : F) = lieDiscriminant F z * lieDiscriminant F (a • y) ∧
      ∀ v w : Q, a * q ((Cartan G y).mkQ v.val) ((Cartan G y).mkQ w.val) =
        B.form v.val (T w).val := by
  let Z : Cartan G y := ⟨z, hzy⟩
  let Y : Cartan G y := ⟨a • y, (Cartan G y).smul_mem a
    (show y ∈ Cartan G y from show ⁅y, y⁆ = 0 from lie_self y)⟩
  obtain ⟨hdz, hiz⟩ := WeylConcrete.lieDiscriminant_eq_det_adRange hy (v := Z)
    (StationaryAlgebra.cartan_eq hy hz hzy)
  obtain ⟨hdy, hiy⟩ := WeylConcrete.lieDiscriminant_eq_det_adRange hy (v := Y)
    (StationaryAlgebra.cartan_eq hy hay Y.2)
  let T := (WeylConcrete.adRange y Z).comp (WeylConcrete.adRange y Y)
  refine ⟨LinearEquiv.ofInjectiveEndo T (hiz.comp hiy), ?_, ?_⟩
  · rw [LinearEquiv.coe_det, hdz, hdy, ← LinearMap.det_comp]
    rfl
  · intro v w
    change _ = B.form v.val (T w).val
    rw [show (T w).val = ⁅z, ⁅a • y, w.val⁆⁆ by
      unfold T
      rw [LinearMap.comp_apply, WeylConcrete.adRange_apply, WeylConcrete.adRange_apply]]
    rw [hq, ← lie_skew v.val z, map_neg, LinearMap.neg_apply, OrbitMeasuresProof.form_skew B hz,
      neg_neg, smul_lie, lie_smul, map_smul, smul_eq_mul]

variable {ψ : UnitaryAdditiveCharacter F}

/-- In the measure attached to the invariant pairing on the complement, the integral
on any sufficiently large compact open subgroup acquires two inverse discriminant factors. -/
theorem integral_of_contains_ball (P : Kernel G ψ) {y z : Space G}
    (hy : Regular G y) (hz : Regular G z) (hzy : z ∈ Cartan G y)
    (q : LinearMap.BilinForm F (Space G ⧸ Cartan G y)) (hs : q.IsSymm) (hn : q.Nondegenerate)
    (hq : ∀ h k : Space G, q ((Cartan G y).mkQ h) ((Cartan G y).mkQ k) =
      P.pairing.form ⁅h, z⁆ ⁅y, k⁆)
    (N : Space G → ℝ) (hcont : Continuous N)
    (hsmul : ∀ (a : F) v, N (a • v) = LocalField.residueNormalizedAbsoluteValue F a * N v) :
    let Q := LinearMap.range (LieAlgebra.ad F (Space G) y)
    let π := (Cartan G y).mkQ
    let dQ := pairingSelfDualMeasure ψ (P.pairing.form.restrict Q)
    ∃ C : ℝ, 0 < C ∧ ∀ (a : F) (r : ℝ), a ≠ 0 → 0 < r → Regular G (a • y) →
      C ≤ LocalField.residueNormalizedAbsoluteValue F a * r ^ 2 →
      ∀ L : AddSubgroup Q, IsCompact (L : Set Q) → IsOpen (L : Set Q) →
      (∀ w : Q, N w.val ≤ r → w ∈ L) →
      (∫ w in (L : Set Q), ψ.complex (a * q (π w.val) (π w.val) / 2) ∂dQ) =
        (↑(lieDiscriminantFactor F z * lieDiscriminantFactor F (a • y)) : ℂ)⁻¹ *
          weilIndex (fun v => ψ.complex (a * q v v / 2)) := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  let Q := LinearMap.range (LieAlgebra.ad F (Space G) y)
  have hc := WeylCartanFacts.isCompl_cartan_range hy
  let e := (Submodule.quotientEquivOfIsCompl (Cartan G y) Q hc).symm
  have hBs := WeylSplit.isSymm_restrict P.pairing.symmetric Q
  have hBn : (P.pairing.form.restrict Q).Nondegenerate := by
    refine WeylSplit.nondegenerate_restrict P.pairing.symmetric P.pairing.nonsingular hc.symm ?_
    intro v hv w hw
    obtain ⟨u, rfl⟩ := hv
    rw [P.pairing.symmetric.eq]
    exact WeylCartanFacts.form_cartan_bracket hy P.pairing hw u
  obtain ⟨C, hC, h⟩ := integral_equiv ψ q hs hn e _ hBs hBn (fun w : Q => N w.val)
    (hcont.comp continuous_subtype_val) (fun a w => hsmul a w.val)
  refine ⟨C, hC, ?_⟩
  intro a r ha hr hay hcr L hLc hLo hL
  obtain ⟨T, hd, hT⟩ := hessian_equiv P.pairing hy hz hzy q hq hay
  have hi := h a r ha hr hcr L hLc hLo hL T hT
  rw [hd, map_mul, Real.sqrt_mul (AbsoluteValue.nonneg _ _)] at hi
  exact hi

/-- Exact quadratic integral over a ball for a continuous ultrametric size function. -/
theorem integral_ball (P : Kernel G ψ) {y z : Space G}
    (hy : Regular G y) (hz : Regular G z) (hzy : z ∈ Cartan G y)
    (q : LinearMap.BilinForm F (Space G ⧸ Cartan G y)) (hs : q.IsSymm) (hn : q.Nondegenerate)
    (hq : ∀ h k : Space G, q ((Cartan G y).mkQ h) ((Cartan G y).mkQ k) =
      P.pairing.form ⁅h, z⁆ ⁅y, k⁆)
    (N : Space G → ℝ) (hcont : Continuous N) (hpos : ∀ v, 0 ≤ N v)
    (hzero : ∀ v, N v = 0 → v = 0)
    (hsmul : ∀ (a : F) v, N (a • v) = LocalField.residueNormalizedAbsoluteValue F a * N v)
    (htri : ∀ v w, N (v + w) ≤ max (N v) (N w)) :
    let Q := LinearMap.range (LieAlgebra.ad F (Space G) y)
    let π := (Cartan G y).mkQ
    let dQ := pairingSelfDualMeasure ψ (P.pairing.form.restrict Q)
    ∃ C : ℝ, 0 < C ∧ ∀ (a : F) (r : ℝ), a ≠ 0 → 0 < r → Regular G (a • y) →
      C ≤ LocalField.residueNormalizedAbsoluteValue F a * r ^ 2 →
      (∫ w in {w : Q | N w.val ≤ r}, ψ.complex (a * q (π w.val) (π w.val) / 2) ∂dQ) =
        (↑(lieDiscriminantFactor F z * lieDiscriminantFactor F (a • y)) : ℂ)⁻¹ *
          weilIndex (fun v => ψ.complex (a * q v v / 2)) := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  let Q := LinearMap.range (LieAlgebra.ad F (Space G) y)
  obtain ⟨C, hC, h⟩ := integral_of_contains_ball P hy hz hzy q hs hn hq N hcont hsmul
  refine ⟨C, hC, ?_⟩
  intro a r ha hr hay hcr
  obtain ⟨L, hL, hLc, hLo⟩ := ball_subgroup (F := F) (fun v : Q => N v.val)
    (hcont.comp continuous_subtype_val) (fun v => hpos v.val)
    (fun v hv => Subtype.ext (hzero v.val hv)) (fun b v => hsmul b v.val)
    (fun v w => htri v.val w.val) hr
  have hi := h a r ha hr hay hcr L hLc hLo (fun w hw => by
    change w ∈ (L : Set Q)
    rw [hL]
    exact hw)
  rw [hL] at hi
  exact hi

end Langlands.Endoscopy.LieKernel.StationaryGauss
