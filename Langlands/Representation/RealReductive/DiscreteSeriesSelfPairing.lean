import Langlands.Representation.RealReductive.DiscreteSeriesTemperedPairing
import Langlands.Representation.Archimedean.AdmissibleGKSchur
import Langlands.Representation.RealReductive.DiscreteSeriesCartanMomentRecognition

/-! # Self-pairings of discrete series coefficients -/

noncomputable section

open MeasureTheory Langlands.Archimedean
open scoped InnerProductSpace TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {π : HilbertRepresentation.{v,w} G}

section Group

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [ν.IsMulRightInvariant] [SFinite ν]

/-- For fixed outer vectors, the coefficient pairing on an irreducible unitary admissible
module is a scalar multiple of its inner product. -/
theorem pairingIntegrand_integral_scalar
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}
    (hπ : IsHarishChandraModuleOf R π.toFrechet ρ d) (hu : π.IsUnitary)
    (ha : Archimedean.IsAdmissible π.action R.maximalCompact) (hi : π.IsIrreducible)
    {x z : π.Space} (hint : ∀ a b : harishChandraSpace R π.toFrechet,
      Integrable (pairingIntegrand π π x (hcSubtype R π a) (hcSubtype R π b) z) ν) :
    ∃ c : ℂ, ∀ a b : harishChandraSpace R π.toFrechet,
      (∫ g, pairingIntegrand π π x a.val b.val z g ∂ν) = c * ⟪hcSubtype R π b, hcSubtype R π a⟫_ℂ := by
  let B := pairingForm (hcSubtype R π) (hcSubtype R π) x z ν hint
  let H := hilbertForm hu hπ.1
  have hirr := isIrreducibleGKModule_of_isHarishChandraModuleOf ha hi hπ
  have hadm := isAdmissibleGKModule_of_isHarishChandraModuleOf ha hπ
  obtain ⟨S, hS, hK⟩ := InvariantPairing.exists_intertwiner_of_invariantPositiveForm ρ ρ H B
    (pairingForm_hcSubtype_kAction hπ hπ hint) hadm hπ.2.2.1 hπ.2.2.2.1 hπ.2.2.1
  let s := Set.range fun Y : R.lieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] Y
  have hs : ∀ X ∈ s, ∀ y, S (d X y) = d X (S y) := by
    rintro _ ⟨Y, rfl⟩ y
    exact InvariantPairing.intertwines_lie_of_form_eq H d d B S hS _
      (pairingForm_hcSubtype_lie hπ hπ hint Y) (hilbertForm_skew hu hπ Y) y
  have hL := InvariantPairing.intertwines_of_span_eq_top S (span_range_one_tmul_eq_top R) hs
  obtain ⟨c, hc⟩ := hirr.exists_eq_algebraMap_of_commute hadm hπ.2.2.1 hπ.2.2.2.1 S
    (fun k => LinearMap.ext (hK k)) (fun X => LinearMap.ext (hL X))
  refine ⟨c, fun a b => ?_⟩
  change B a b = _
  rw [hS, hc]
  change ⟪hcSubtype R π b, c • hcSubtype R π a⟫_ℂ = _
  exact inner_smul_right _ _ _

end Group

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]

local notation "KF" => kFiniteVectors (linearRepresentation π.action) R.maximalCompact

/-- Apply the scalar pairing on the norm-one group to a full slice. -/
theorem discreteSeries_pairing_scalar (hI : R.IsInnerType) (h : R.zeroGroup = ⊤)
    (hi : π.IsIrreducible) (hd : IsDiscreteSeries R π μ)
    {x z : π.Space} (hx : x ∈ KF) (hz : z ∈ KF) :
    ∃ c : ℂ, ∀ a ∈ KF, ∀ b ∈ KF,
      (∫ g : R.zeroGroup, pairingIntegrand π π x a b z (g : G) ∂μ) = c * ⟪b, a⟫_ℂ := by
  let S := R.zeroReductive hI
  let p := π.restrict R.zeroGroup
  have hp : p.IsIrreducible :=
    ⟨hi.1, fun W hc hiW => hi.2 W hc fun g y hy => hiW ((R.fullSliceEquiv h).symm g) y hy⟩
  have hu := R.isUnitary_restrict_zeroGroup π hd.1
  have ha := S.isAdmissible_of_isIrreducible_isUnitary p hp hu
  have := R.isInvInvariant_zeroGroup_haar hI μ
  have := R.isMulRightInvariant_zeroGroup_haar hI μ
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  have hint (a b : harishChandraSpace S p.toFrechet) :
      Integrable (pairingIntegrand p p x (hcSubtype S p a) (hcSubtype S p b) z) μ := by
    have ha' := hd.2 x hx _ ((R.mem_kFiniteVectors_restrict_iff hI π _).1 a.2.1)
    have hb' := hd.2 _ ((R.mem_kFiniteVectors_restrict_iff hI π _).1 b.2.1) z hz
    apply (ha'.integrable_mul (hb'.comp_measurePreserving (Measure.measurePreserving_inv μ))).congr
    filter_upwards with g
    exact congrArg (fun w => ⟪x, π.action (g : G) a.val⟫_ℂ * w)
      (inner_action_inv_right hd.1 g b.val z)
  obtain ⟨c, hc⟩ := pairingIntegrand_integral_scalar
    (isHarishChandraModuleOf_harishChandra S p.toFrechet) hu ha hp hint
  have hmem (a : π.Space) (ha' : a ∈ KF) : a ∈ harishChandraSpace S p.toFrechet := by
    rw [harishChandraSpace_eq_kFiniteVectors S p.toFrechet ha]
    exact (R.mem_kFiniteVectors_restrict_iff hI π a).2 ha'
  exact ⟨c, fun a ha' b hb' => hc ⟨a, hmem a ha'⟩ ⟨b, hmem b hb'⟩⟩

private theorem self_integral_ne_zero (hd : IsDiscreteSeries R π μ)
    {x : π.Space} (hx : x ∈ KF) (hx0 : x ≠ 0) :
    (∫ g : R.zeroGroup, pairingIntegrand π π x x x x (g : G) ∂μ) ≠ 0 := by
  let f (g : R.zeroGroup) := ⟪x, π.action (g : G) x⟫_ℂ
  have hf : Continuous f := (continuous_inner_action_right (π := π) x x).comp continuous_subtype_val
  have h₂ : MemLp f 2 μ := hd.2 x hx x hx
  have hpos := integral_pos_of_integrable_nonneg_nonzero (μ := μ) (hf.norm.mul hf.norm)
    (h₂.norm.integrable_mul h₂.norm) (fun g => mul_self_nonneg _) (x := 1)
    (by simp [f, hx0])
  have he (g : R.zeroGroup) : pairingIntegrand π π x x x x (g : G) =
      ((‖f g‖ * ‖f g‖ : ℝ) : ℂ) := by
    unfold pairingIntegrand
    rw [← sq, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold f
    rw [inner_conj_symm]
  simp_rw [he]
  rw [integral_complex_ofReal, Complex.ofReal_ne_zero]
  exact hpos.ne'

private theorem pairing_swap (hI : R.IsInnerType) (hd : IsDiscreteSeries R π μ)
    (a b c d : π.Space) :
    (∫ g : R.zeroGroup, pairingIntegrand π π a b c d (g : G) ∂μ) =
      ∫ g : R.zeroGroup, pairingIntegrand π π c d a b (g : G) ∂μ := by
  have := R.isInvInvariant_zeroGroup_haar hI μ
  rw [← integral_inv_eq_self (μ := μ) (fun g : R.zeroGroup => pairingIntegrand π π a b c d (g : G))]
  apply integral_congr_ae
  filter_upwards with g
  simp only [pairingIntegrand, Subgroup.coe_inv, inner_action_inv_right hd.1,
    inner_action_inv_left hd.1, mul_comm]

/-- The factor in Schur orthogonality obtained by normalizing the squared diagonal
coefficient at `x` by the fourth power of the norm of `x`. -/
def diagonalSchurFactor (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) (π : HilbertRepresentation.{v,w} G) (x : π.Space) : ℂ :=
  (∫ g : R.zeroGroup, pairingIntegrand π π x x x x (g : G) ∂μ) / ⟪x, x⟫_ℂ ^ 2

/-- The diagonal inverse coefficient of a nonzero compact-finite vector pairs with
any compact-finite diagonal coefficient by a fixed nonzero multiple of the squared
absolute value of the inner product. -/
theorem discreteSeries_diagonal_pairing (hI : R.IsInnerType) (h : R.zeroGroup = ⊤)
    (hi : π.IsIrreducible) (hd : IsDiscreteSeries R π μ)
    {x : π.Space} (hx : x ∈ KF) (hx0 : x ≠ 0) :
    diagonalSchurFactor R μ π x ≠ 0 ∧ ∀ y ∈ KF,
      (∫ g : R.zeroGroup, ⟪x, π.action (g : G)⁻¹ x⟫_ℂ * ⟪y, π.action (g : G) y⟫_ℂ ∂μ) =
        diagonalSchurFactor R μ π x * (‖⟪y, x⟫_ℂ‖ ^ 2 : ℝ) := by
  obtain ⟨k, hk⟩ := discreteSeries_pairing_scalar hI h hi hd hx hx
  have hxx : ⟪x, x⟫_ℂ ≠ 0 := by simp [hx0]
  have hk0 : k ≠ 0 := by
    intro hz
    exact self_integral_ne_zero hd hx hx0 (by rw [hk x hx x hx, hz, zero_mul])
  have hfactor : diagonalSchurFactor R μ π x = k / ⟪x, x⟫_ℂ := by
    rw [diagonalSchurFactor, hk x hx x hx, sq, mul_div_mul_right _ _ hxx]
  rw [hfactor]
  refine ⟨div_ne_zero hk0 hxx, fun y hy => ?_⟩
  obtain ⟨l, hl⟩ := discreteSeries_pairing_scalar hI h hi hd hy hx
  have hl' : l * ⟪x, x⟫_ℂ = k * ⟪y, x⟫_ℂ := by
    rw [← hl x hx x hx, pairing_swap hI hd, hk x hx y hy]
  have he (g : R.zeroGroup) : ⟪x, π.action (g : G)⁻¹ x⟫_ℂ * ⟪y, π.action (g : G) y⟫_ℂ =
      pairingIntegrand π π y y x x (g : G) := by
    rw [inner_action_inv_right hd.1, mul_comm]
    rfl
  simp_rw [he]
  rw [hl y hy x hx, (eq_div_iff hxx).mpr hl', ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, inner_conj_symm]
  ring

end Langlands.RealReductive
