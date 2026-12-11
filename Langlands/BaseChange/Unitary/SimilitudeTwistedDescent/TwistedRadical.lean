import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.TwistedFactors
import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.TwistedOrbitClosed
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ParabolicModulus

/-! # The cyclic action on the unipotent radical

Let `D` be an unramified similitude datum with cyclic action `θ` on the upper similitude group
`G_L`, `P` a standard Levi shape of the base model and `PL` its scalar extension, with Levi `M_L`
and unipotent radical `N_L`. For `y ∈ M_L`, the twisted conjugation `u ↦ u⁻¹ y θ(u)` on `N_L`
becomes, after the substitution `v = θ(u)`, the displacement `v ↦ α(v)⁻¹ v` of the automorphism
`α = Ad(y⁻¹) ∘ θ⁻¹`. This module shows that `θ` preserves the radical filtration and the Haar
measure of `N_L`, computes the image of Haar measure under the displacement of `α`, and
identifies the modulus and this Jacobian at a norm of `γ` with the factors of `γ` over `F`. -/

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory
open Langlands.TraceFormula Langlands.QuotientIntegration
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

/-- Conjugation `g ↦ x g x⁻¹` as an automorphism of topological groups. -/
def conjHomeomorph {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (x : G) :
    G ≃ₜ* G where
  toMulEquiv := MulAut.conj x
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := by
    change Continuous fun g => x⁻¹ * g * x
    exact (continuous_const.mul continuous_id).mul continuous_const

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n) (P : StandardLeviShape D.base.unitary)

attribute [local instance] upperMatrixModule upperMatrix_isScalarTower finiteDimensional_baseMatrix
  free_upperMatrix finite_upperMatrix finiteDimensional_upperMatrix

/-! ### The action on the radical filtration -/

theorem matrixUnit_action_sub_one (g : D.upper.G) :
    (D.upper.matrixUnit (D.action g)).val - 1 =
      D.matrixAction ((D.upper.matrixUnit g).val - 1) := by
  rw [D.action_matrixUnit, map_sub, map_one, ambientAction_val]

theorem matrixUnit_action_symm_val (g : D.upper.G) :
    (D.upper.matrixUnit (D.action.symm g)).val = D.matrixAction.symm (D.upper.matrixUnit g).val := by
  apply D.matrixAction.injective
  rw [RingEquiv.apply_symm_apply, ← ambientAction_val, ← D.action_matrixUnit,
    MulEquiv.apply_symm_apply]

/-- The cyclic action preserves every step of the radical filtration of `PL`. -/
theorem action_mem_ringRadicalFiltration_iff (r : ℕ) (g : D.upper.G) :
    D.action g ∈ D.upper.ringRadicalFiltration (D.upperLeviShape P) r ↔
      g ∈ D.upper.ringRadicalFiltration (D.upperLeviShape P) r := by
  rw [D.upper.mem_ringRadicalFiltration_iff, D.upper.mem_ringRadicalFiltration_iff,
    matrixUnit_action_sub_one]
  constructor
  · intro h
    have h' := D.matrixAction_symm_mem_ringSupportSubmodule
      (fun v i j => (P.blockOf v i : ℕ) + r + 1 ≤ P.blockOf v j) h
    rwa [RingEquiv.symm_apply_apply] at h'
  · exact D.matrixAction_mem_ringSupportSubmodule
      (fun v i j => (P.blockOf v i : ℕ) + r + 1 ≤ P.blockOf v j)

theorem action_mem_parabolicRadical_iff (g : D.upper.G) :
    D.action g ∈ D.upper.parabolicRadical (D.upperLeviShape P) ↔
      g ∈ D.upper.parabolicRadical (D.upperLeviShape P) := by
  rw [← D.upper.ringRadicalFiltration_zero]
  exact D.action_mem_ringRadicalFiltration_iff P 0 g

/-- The layer vector of `θ⁻¹(g)` is `θ⁻¹` of the layer vector of `g`. -/
theorem ringLayerVector_action_symm (r : ℕ) (g : D.upper.G) :
    D.upper.ringLayerVector (D.upperLeviShape P) r (D.action.symm g) =
      D.matrixAction.symm (D.upper.ringLayerVector (D.upperLeviShape P) r g) := by
  have hpart (X : D.upper.unitary.R) : D.upper.ringLayerPart (D.upperLeviShape P) r X =
      D.upper.ringSupportProj (fun k => (fun v i j => (P.blockOf v j : ℕ) =
        P.blockOf v i + r + 1) (D.componentSource k)) X := by
    funext w i j
    refine @if_congr _ _ _ ?_ ?_ _ _ _ _ Iff.rfl rfl rfl
  have e : (D.upper.matrixUnit (D.action.symm g)).val - 1 =
      D.matrixAction.symm ((D.upper.matrixUnit g).val - 1) := by
    rw [matrixUnit_action_symm_val, map_sub, map_one]
  unfold SimilitudeModel.ringLayerVector
  rw [hpart, hpart, D.matrixAction_symm_ringSupportProj
      (fun v i j => (P.blockOf v j : ℕ) = P.blockOf v i + r + 1), e]

/-! ### The action on the radical and its Haar measure -/

/-- The cyclic action restricted to the unipotent radical of `PL`. -/
def radicalAction : D.upper.parabolicRadical (D.upperLeviShape P) ≃ₜ*
    D.upper.parabolicRadical (D.upperLeviShape P) :=
  subgroupAutomorphism _ D.actionHomeomorph (D.action_mem_parabolicRadical_iff P)

@[simp] theorem radicalAction_val (u : D.upper.parabolicRadical (D.upperLeviShape P)) :
    (D.radicalAction P u).val = D.action u.val := rfl

theorem action_mem_K_iff_of_period (g : D.upper.G) :
    D.action g ∈ D.upper.K.subgroup ↔ g ∈ D.upper.K.subgroup := by
  constructor
  · intro h
    have hpow (j : ℕ) (x : D.upper.G) (hx : x ∈ D.upper.K.subgroup) :
        (D.action ^ j) x ∈ D.upper.K.subgroup := by
      induction j with
      | zero => exact hx
      | succ j ih =>
        rw [pow_succ', MulAut.mul_apply]
        exact D.action_mem_K _ ih
    have h' := hpow (D.degree - 1) _ h
    rwa [← action_symm_eq_pow, MulEquiv.symm_apply_apply] at h'
  · exact D.action_mem_K g

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

/-- **The cyclic action preserves the Haar measure of the radical.** It preserves the integral
points of the radical, which have volume one. -/
theorem map_radicalAction :
    (D.upper.parabolicRadicalHaar (D.upperLeviShape P)).map (D.radicalAction P) =
      D.upper.parabolicRadicalHaar (D.upperLeviShape P) := by
  let PL := D.upperLeviShape P
  have hpre : D.radicalAction P ⁻¹'
      ((D.upper.parabolicRadicalLevel PL).subgroup : Set (D.upper.parabolicRadical PL)) =
      (D.upper.parabolicRadicalLevel PL).subgroup := by
    ext u
    change D.action u.val ∈ D.upper.K.subgroup ↔ u.val ∈ D.upper.K.subgroup
    exact D.action_mem_K_iff_of_period u.val
  have h := mulEquivHaarChar_smul_preimage (D.upper.parabolicRadicalHaar PL)
    (X := ((D.upper.parabolicRadicalLevel PL).subgroup : Set (D.upper.parabolicRadical PL)))
    (D.radicalAction P)
  rw [hpre, D.upper.parabolicRadicalHaar_level] at h
  have hone : mulEquivHaarChar (D.radicalAction P) = 1 := by
    simpa [ENNReal.smul_def] using h
  have hm := mulEquivHaarChar_smul_map (D.upper.parabolicRadicalHaar PL) (D.radicalAction P)
  rwa [hone, one_smul] at hm

/-! ### The twisted automorphism of a Levi element -/

/-- The automorphism `α = Ad(y⁻¹) ∘ θ⁻¹` of `G_L` attached to a Levi element `y`. -/
def leviTwist (y : D.upper.standardLevi (D.upperLeviShape P)) : D.upper.G ≃ₜ* D.upper.G :=
  D.actionHomeomorph.symm.trans (conjHomeomorph (y⁻¹ : D.upper.standardLevi _).val)

theorem leviTwist_apply (y : D.upper.standardLevi (D.upperLeviShape P)) (g : D.upper.G) :
    D.leviTwist P y g =
      (y⁻¹ : D.upper.standardLevi _).val * D.action.symm g *
        ((y⁻¹ : D.upper.standardLevi _).val)⁻¹ := rfl

theorem leviTwist_mem_iff (y : D.upper.standardLevi (D.upperLeviShape P)) (r : ℕ)
    (g : D.upper.G) :
    D.leviTwist P y g ∈ D.upper.ringRadicalFiltration (D.upperLeviShape P) r ↔
      g ∈ D.upper.ringRadicalFiltration (D.upperLeviShape P) r := by
  have hN := D.upper.mem_normalizer_ringRadicalFiltration (D.upperLeviShape P) (y⁻¹).property r
  rw [leviTwist_apply, ← Subgroup.mem_normalizer_iff.mp hN,
    ← D.action_mem_ringRadicalFiltration_iff P r (D.action.symm g), MulEquiv.apply_symm_apply]

/-- The layer vectors transform under `α` by the twisted layer map of `y`. -/
theorem ringLayerVector_leviTwist (y : D.upper.standardLevi (D.upperLeviShape P)) (r : ℕ)
    (g : D.upper.G) :
    D.upper.ringLayerVector (D.upperLeviShape P) r (D.leviTwist P y g) =
      D.twistedLayerMap (D.upper.matrixUnit y.val)
        (D.upper.ringLayerVector (D.upperLeviShape P) r g) := by
  rw [leviTwist_apply, D.upper.ringLayerVector_conj _ (y⁻¹).property,
    ringLayerVector_action_symm, twistedLayerMap_apply, InvMemClass.coe_inv, map_inv]

omit [NeZero n] in
/-- The twisted layer map of a Levi element preserves the skew-adjoint layers over `F`. -/
theorem twistedLayerMap_mem_ringSkewLayerScalars
    (y : D.upper.standardLevi (D.upperLeviShape P)) (r : ℕ) {Y : D.upper.unitary.R}
    (hY : Y ∈ D.upper.ringSkewLayerScalars (D.upperLeviShape P) F r) :
    D.twistedLayerMap (D.upper.matrixUnit y.val) Y ∈
      D.upper.ringSkewLayerScalars (D.upperLeviShape P) F r :=
  D.twistedLayerMap_mem_ringSkewLayer P y r hY

theorem leviTwist_mem_parabolicRadical_iff (y : D.upper.standardLevi (D.upperLeviShape P))
    (g : D.upper.G) :
    D.leviTwist P y g ∈ D.upper.parabolicRadical (D.upperLeviShape P) ↔
      g ∈ D.upper.parabolicRadical (D.upperLeviShape P) := by
  rw [← D.upper.ringRadicalFiltration_zero]
  exact D.leviTwist_mem_iff P y 0 g

/-- **The displacement of `α` on the radical.** The image of a Haar measure of `N_L` under
`v ↦ α(v)⁻¹ v` is the Haar measure divided by `∏_r |det_F(1 - Φ)|`, with `Φ` the twisted layer
map of `y` on the `r`-th skew-adjoint layer. -/
theorem map_twistedConjugationMap_leviTwist (yS : D.extension.Lˣ)
    (hy : Tendsto (fun j : ℕ => D.upper.scalar ((yS ^ j : D.extension.Lˣ) : D.extension.L))
      atTop (𝓝 0))
    (hk : Continuous (algebraMap F D.extension.L))
    (y : D.upper.standardLevi (D.upperLeviShape P))
    (hT : ∀ r, LinearMap.det (LinearMap.id - (D.twistedLayerMap (D.upper.matrixUnit y.val)).restrict
      (fun _ hY => D.twistedLayerMap_mem_ringSkewLayerScalars P y r hY)) ≠ 0)
    [MeasurableSpace (D.upper.parabolicRadical (D.upperLeviShape P))]
    [BorelSpace (D.upper.parabolicRadical (D.upperLeviShape P))]
    (μ : Measure (D.upper.parabolicRadical (D.upperLeviShape P))) [μ.IsHaarMeasure] :
    μ.map (twistedConjugationMap (subgroupAutomorphism _ (D.leviTwist P y)
        (D.leviTwist_mem_parabolicRadical_iff P y))) =
      ((∏ r ∈ Finset.range n, residueAbsoluteNNReal F (LinearMap.det (LinearMap.id -
        (D.twistedLayerMap (D.upper.matrixUnit y.val)).restrict
          (fun _ hY => D.twistedLayerMap_mem_ringSkewLayerScalars P y r hY))))⁻¹ : ℝ≥0) • μ := by
  have : Invertible (2 : D.extension.L) := D.invertibleTwoExtension
  have key := fun [MeasurableSpace (D.upper.ringRadicalFiltration (D.upperLeviShape P) 0)]
      [BorelSpace (D.upper.ringRadicalFiltration (D.upperLeviShape P) 0)]
      (ν : Measure (D.upper.ringRadicalFiltration (D.upperLeviShape P) 0)) [ν.IsHaarMeasure] =>
    D.upper.ring_map_twistedConjugationMap_of_layers (D.upperLeviShape P) F yS hy hk
      (D.leviTwist P y) (fun r _ g => D.leviTwist_mem_iff P y r g)
      (D.twistedLayerMap (D.upper.matrixUnit y.val))
      (fun r Y hY => D.twistedLayerMap_mem_ringSkewLayerScalars P y r hY)
      (fun r _ g _ => D.ringLayerVector_leviTwist P y r g) hT ν
  suffices h : ∀ (U : Subgroup D.upper.G),
      D.upper.ringRadicalFiltration (D.upperLeviShape P) 0 = U →
      ∀ (hU : ∀ g, D.leviTwist P y g ∈ U ↔ g ∈ U) [MeasurableSpace U] [BorelSpace U]
        (ν : Measure U) [ν.IsHaarMeasure],
        ν.map (twistedConjugationMap (subgroupAutomorphism U (D.leviTwist P y) hU)) =
          ((∏ r ∈ Finset.range n, residueAbsoluteNNReal F (LinearMap.det (LinearMap.id -
            (D.twistedLayerMap (D.upper.matrixUnit y.val)).restrict
              (fun _ hY => D.twistedLayerMap_mem_ringSkewLayerScalars P y r hY))))⁻¹ : ℝ≥0) •
            ν from
    h _ (D.upper.ringRadicalFiltration_zero _) _ μ
  intro U hU
  subst hU
  intro hU' _ _ ν _
  exact key ν

/-! ### The factors at a norm -/

omit [NeZero n] in
/-- A unit that is block diagonal in every component lies in `ringDiagUnits`. -/
theorem mem_ringDiagUnits_of_leviSubgroup {h : D.upper.H}
    (hh : ∀ w : D.upper.unitary.W, MulEquiv.piUnits h w ∈
      ((D.upperLeviShape P).blocks w).leviSubgroup (D.upper.unitary.B w)) :
    h ∈ D.upper.ringDiagUnits (D.upperLeviShape P) := by
  have key (g : D.upper.H) (hg : ∀ w : D.upper.unitary.W, MulEquiv.piUnits g w ∈
      ((D.upperLeviShape P).blocks w).leviSubgroup (D.upper.unitary.B w)) :
      g.val ∈ D.upper.ringDiagBlocks (D.upperLeviShape P) := by
    intro w i j hij
    let B := (D.upperLeviShape P).blocks w
    have h0 := (mem_leviSubgroup_iff_offBlock_eq_zero B (MulEquiv.piUnits g w)).mp (hg w)
    obtain ⟨⟨k, a⟩, rfl⟩ := B.indexEquiv.surjective i
    obtain ⟨⟨l, b⟩, rfl⟩ := B.indexEquiv.surjective j
    change g.val w (B.index k a) (B.index l b) = 0
    apply h0 k l a b
    simpa only [GeneralLinear.BlockShape.coordinateBlock, B, Equiv.symm_apply_apply] using hij
  refine (D.upper.mem_ringDiagUnits _).mpr ⟨key h hh, key h⁻¹ fun w => ?_⟩
  rw [map_inv]
  exact inv_mem (hh w)

/-- The ordered norm of a twisted conjugate of a Levi norm of `γ` is conjugate to the base
change of `γ` by a block-diagonal unit. -/
theorem exists_orderedNorm_eq_of_isLeviNormOf {γ : D.base.standardLevi P}
    {δ : D.upper.standardLevi (D.upperLeviShape P)} (hN : D.IsLeviNormOf P γ δ)
    (m : D.upper.standardLevi (D.upperLeviShape P)) :
    ∃ c ∈ D.upper.ringDiagUnits (D.upperLeviShape P),
      orderedNorm D.ambientAction D.degree
          (D.upper.matrixUnit (m⁻¹ * δ * D.leviAction P m).val) =
        c⁻¹ * D.ambientExtend (D.base.matrixUnit γ.val) * c := by
  obtain ⟨-, h, hh, hconj⟩ := hN
  refine ⟨h⁻¹ * D.upper.matrixUnit m.val,
    mul_mem (inv_mem (D.mem_ringDiagUnits_of_leviSubgroup P hh))
      (D.upper.matrixUnit_mem_ringDiagUnits _ m.property), ?_⟩
  have hval : (m⁻¹ * δ * D.leviAction P m).val = m.val⁻¹ * δ.val * D.action m.val := rfl
  rw [hval, ← D.norm_matrixUnit, D.norm_twistedConj, map_mul, map_mul, map_inv, ← hconj,
    MulAut.conj_apply, baseChange_matrixUnit]
  group

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
