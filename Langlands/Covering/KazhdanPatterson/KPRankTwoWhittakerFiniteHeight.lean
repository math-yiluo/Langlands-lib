import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalWeight
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerComplexWeights
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceHeightProduct
import Langlands.Covering.KazhdanPatterson.KPPlaceSetReferenceIntegral
import Langlands.Covering.KazhdanPatterson.KPLocalIntegralSplittingProof
import Langlands.Covering.GenuineBorelFlatTorusLaw
import Langlands.Covering.GenuineBorelUnipotentSplitting

/-! # The finite local height on the rank-two root line -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.GenuineAutomorphic
open PrimitiveAdelicHeight
open KTheory (placeCompletion)
open NormalizedTwoCocycle.Extension (projection)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))

local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "E[" v "]" => NormalizedTwoCocycle.Extension (D.localCocycle (Sum.inl v))
local notation "π[" v "]" => projection (D.localCocycle (Sum.inl v))
local notation "p" => kpNumberFieldAdelicProjection D
local notation "j[" v "]" => D.localEmbedding (Sum.inl v)
local notation "I[" v "]" => GeneralLinearGroup.integralSubgroup (Fin 2) (O (Sum.inl v))

theorem kpRankTwoWhittaker_mem_standardCompact_of_integral (v : FinitePlace K)
    (x : E[v]) (hx : π[v] x ∈ I[v]) : p (j[v] x) ∈ standardCompact K 2 := by
  refine (mem_standardCompact_iff K 2 _).2 ⟨?_, ?_⟩
  · rw [infinite_kpNumberFieldAdelicProjection_localEmbedding]
    exact one_mem _
  apply finite_mem_standardIntegral_of_forall_kpAdelicGLEval
  intro w
  change kpAdelicGLEval 2 (.inl w) (p (D.coverMap (RestrictedProduct.mulSingle _ (.inl v) x))) ∈ _
  rw [kpAdelicGLEval_projection_coverMap]
  by_cases hw : w = v
  · subst w
    rw [RestrictedProduct.mulSingle_eq_same]
    exact hx
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ (show Sum.inl w ≠ (Sum.inl v : KTheory.NumberFieldPlace K)
        from fun h => hw (Sum.inl.inj h))]
    exact one_mem _

omit [NeZero n] in
theorem KPRankTwoWhittakerLevels.integral_of_mem {S : Finset (FinitePlace K)}
    (L : KPRankTwoWhittakerLevels D S) (v : FinitePlace K) {x : E[v]}
    (hx : x ∈ KPRankTwoWhittakerLevels.localLevel D L v) : π[v] x ∈ I[v] := by
  by_cases hv : v ∈ S
  · simp [KPRankTwoWhittakerLevels.localLevel, hv] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    rw [L.projection_splitAt ⟨v, hv⟩ ⟨g, hg⟩]
    obtain ⟨a, _, ha⟩ := hg
    change g ∈ I[v]
    rw [← ha, GeneralLinearGroup.mem_integralSubgroup, ← map_inv]
    exact ⟨fun i j => (a i j).property, fun i j => (a⁻¹ i j).property⟩
  · have h : x ∈ D.liftedLevel (.inl v) := by
      simpa [KPRankTwoWhittakerLevels.localLevel, hv] using hx
    have h' := ((D.mem_liftedLevel_iff _ _).mp h).2
    simp only [adelicTameLinearLevel, ite_eq_left (L.tameAway v hv)] at h'
    exact h'

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {σ : RationalGL K 2 →* D.cocycle.Extension}
  (U : letI := D.adelicTopology
    UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)

set_option maxHeartbeats 800000 in
/-- The embedded height at a finite place sees only the ratio of the two diagonal
entries in a torus-unipotent-integral decomposition. -/
theorem kpLocalHeightCharacter_kpRankTwoRootDirection (v : FinitePlace K)
    {t u k : E[v]} (ht : t ∈ kpLocalTorusPreimage D (.inl v))
    (hu : u ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v)) (hk : π[v] k ∈ I[v]) (z : ℂ) :
    kpLocalHeightCharacter D (z • kpRankTwoRootDirection) (.inl v) (t * u * k) =
      (kpRankTwoLocalRootAbs D (.inl v) t : ℂ) ^ (z / 2) := by
  let := D.adelicTopology
  obtain ⟨d, hd⟩ := ht
  have ht' := kpNumberFieldAdelicProjection_localEmbedding_of_diagonal D (.inl v) t d
    (by change (π[v] t).val = _; rw [← hd]; rfl)
  have hu' : p (j[v] u) ∈ GeneralLinear.upperUnipotent 2 (Adeles K) := by
    obtain ⟨Y, hY⟩ := hu
    have h1 := U.isUnipotentLift (show 1 + 1 = 2 from rfl) (Multiplicative.toAdd Y)
    rw [ofAdd_toAdd, hY, KPRankTwoGaussExpansion.localEmbedding_decEq D _ inferInstance] at h1
    rw [h1]
    exact blockUnipotent_mem_upperUnipotent _ _
  have hk' : IsBorelIwasawaDiagonal (p (j[v] k)) 1 := by
    refine ⟨1, _, ⟨(one_mul _).symm, one_mem _,
      kpRankTwoWhittaker_mem_standardCompact_of_integral D v k hk⟩, ?_⟩
    intro i
    simp
  let a := fun i => kpPlaceIdeleInclusion (.inl v) (d i)
  have h : IsBorelIwasawaDiagonal (p (j[v] (t * u * k))) a := by
    rw [mul_assoc, map_mul, map_mul, ht', map_mul, map_mul]
    simpa only [mul_one] using (hk'.unipotent_mul hu').diagonal_mul a
  let e : placeCompletion K (.inl v) ≃+* FiniteCompletion K v := finitePlaceCompletionRingEquiv v
  have he (i : Fin 2) : ((iwasawaNorm K 2 i (p (j[v] (t * u * k))) : NNReal) : ℝ) =
      ‖e (d i)‖ := by
    rw [h.iwasawaNorm_eq, show a i = _ from kpPlaceIdeleInclusion_inl v (d i),
      IdeleAbsoluteValue.coe_full_finiteIdeleInclusion]
    rfl
  have hpos (i : Fin 2) : 0 < ‖e (d i)‖ := norm_pos_iff.mpr ((map_ne_zero e).mpr (d i).ne_zero)
  have hroot : kpRankTwoLocalRootAbs D (.inl v) t = ‖e (d 0)‖ / ‖e (d 1)‖ := by
    change ‖e ((π[v] t).val 0 0 / (π[v] t).val 1 1)‖ = _
    rw [← hd, GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq, map_div₀, norm_div]
  have hdiv := div_pos (hpos 0) (hpos 1)
  unfold kpLocalHeightCharacter borelIwasawaHeightCharacter
  rw [Fin.sum_univ_two, he, he, hroot, Complex.cpow_def_of_ne_zero (by exact_mod_cast hdiv.ne'),
    ← Complex.ofReal_log hdiv.le, Real.log_div (hpos 0).ne' (hpos 1).ne', Complex.ofReal_sub]
  congr 1
  simp [kpRankTwoRootDirection]
  ring

private theorem inv_diagonal_mul_mem_upperUnipotent_of_entries {R : Type*} [Field R]
    (b : Langlands.GeneralLinear 2 R) (d : Fin 2 → Rˣ)
    (hb : ∀ i j, j < i → b.val i j = 0) (hd : ∀ i, b.val i i = (d i : R)) :
    (diagonalMatrixUnits R d)⁻¹ * b ∈ GeneralLinear.upperUnipotent 2 R := by
  rw [GeneralLinear.mem_upperUnipotent_iff]
  constructor
  · intro i j hij
    change (((diagonalMatrixUnits R d)⁻¹ * b).val) i j = 0
    rw [Units.val_mul, ← map_inv, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
      Matrix.diagonal_mul, hb i j hij, mul_zero]
  · intro i
    change (((diagonalMatrixUnits R d)⁻¹ * b).val) i i = 1
    rw [Units.val_mul, ← map_inv, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
      Matrix.diagonal_mul, hd, Pi.inv_apply, Units.inv_mul]

set_option maxHeartbeats 800000 in
/-- At a tame finite place lift the Iwasawa decomposition, absorbing the central
ambiguity into the unrestricted torus preimage. -/
theorem exists_kpRankTwoWhittakerIwasawa (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    (v : FinitePlace K) (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (x : E[v]) :
    ∃ t ∈ kpLocalTorusPreimage D (.inl v), ∃ u ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v),
      ∃ k ∈ D.liftedLevel (.inl v), x = t * u * k := by
  obtain ⟨a, b, c, ⟨he, hb, hc⟩, ha⟩ := exists_isBorelIwasawaDiagonal (p (j[v] x))
  let B := kpAdelicGLEval 2 (.inl v) b
  let d := fun i => Units.map (kpAdeleEval (.inl v)).toMonoidHom (a i)
  have hB : ∀ i j, j < i → B.val i j = 0 := by
    intro i j hij
    change kpAdeleEval (.inl v) (b.val i j) = 0
    rw [(GeneralLinear.mem_upperTriangularSubgroup_iff b).mp hb i j hij, map_zero]
  have hd : ∀ i, B.val i i = (d i : placeCompletion K (.inl v)) := by
    intro i
    change kpAdeleEval (.inl v) (b.val i i) = _
    rw [ha]
    rfl
  let m : GeneralLinear.upperUnipotent 2 (placeCompletion K (.inl v)) :=
    ⟨_, inv_diagonal_mul_mem_upperUnipotent_of_entries B d hB hd⟩
  let u := kpLocalUpperUnipotentLift D hA (.inl v) m
  let k := NormalizedTwoCocycle.Extension.sectionMap (D.localCocycle (.inl v))
    (kpAdelicGLEval 2 (.inl v) c)
  have hk : k ∈ D.liftedLevel (.inl v) := (D.mem_liftedLevel_iff _ _).mpr
    ⟨rfl, kpAdelicGLEval_mem_adelicTameLinearLevel_of_mem_standardCompact v hv hc⟩
  have hx : π[v] x = B * π[v] k := by
    have he' := congrArg (kpAdelicGLEval 2 (.inl v)) he
    rw [kpAdelicGLEval_projection_localEmbedding_self, map_mul] at he'
    exact he'
  have hu : π[v] u = (diagonalMatrixUnits _ d)⁻¹ * B :=
    projection_kpLocalUpperUnipotentLift D hA (.inl v) m
  refine ⟨x * k⁻¹ * u⁻¹, ⟨d, ?_⟩,
    u, kpLocalUpperUnipotentLift_mem_kpRankTwoWhittakerLocalUnipotent D U hA _ m,
    k, hk, by group⟩
  rw [map_mul, map_mul, map_inv, map_inv, hx, hu]
  group

end Langlands.KazhdanPatterson
