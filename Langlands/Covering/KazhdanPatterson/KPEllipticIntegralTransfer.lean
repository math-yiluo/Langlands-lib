import Langlands.Covering.KazhdanPatterson.KPEllipticPowerMap
import Langlands.Covering.KazhdanPatterson.KPTorusRegularPowerAE
import Langlands.Covering.KazhdanPatterson.KPPowerImageIntegral
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable

/-! # Cancellation of the elliptic power index in normalized torus integrals -/

namespace Langlands.KazhdanPatterson

open MeasureTheory Set BaseChange JacquetLanglands
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (scalar scalarToCenter)

attribute [local instance] trivialCoefficientAction

private theorem compact_ordinary {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r : ℕ} (hr : 0 < r) (g : GeneralLinear r F)
    (hg : IsRegularElliptic g) : CompactSpace (glCentralizer g ⧸
      (Subgroup.center (GeneralLinear r F)).subgroupOf (glCentralizer g)) := by
  obtain ⟨K, hK, hs⟩ := exists_isCompact_scalar_mul_glCentralizer hr g hg
  apply Induction.compactSpace_quotient_of_compact_representatives _ hK
  intro t
  obtain ⟨a, k, hk, he⟩ := hs t
  refine ⟨k, hk, ⟨scalar a, scalar_mem_glCentralizer g a⟩,
    (scalarToCenter (n := r) a).property, Subtype.ext ?_⟩
  exact he.trans (Matrix.GeneralLinearGroup.scalar_commute _ _)

private theorem cancel_index {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (a : X → ℂ) (b : Y → ℂ) (φ : X → Y) (i : ℕ) (hi : i ≠ 0)
    (h : ((μ univ).toReal : ℂ)⁻¹ * (∫ x, b (φ x) ∂μ) =
      (i : ℂ) * (((ν univ).toReal : ℂ)⁻¹ * (∫ y, b y ∂ν)))
    (he : ∀ᵐ x ∂μ, b (φ x) = (i : ℂ) * a x) :
    ((μ univ).toReal : ℂ)⁻¹ * (∫ x, a x ∂μ) = ((ν univ).toReal : ℂ)⁻¹ * ∫ y, b y ∂ν := by
  rw [integral_congr_ae he, integral_const_mul, mul_left_comm] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hi) h

/-- The factor `(n/C)^2` in a regular power identity cancels the index when
both elliptic torus integrals are normalized by their total volumes. -/
def KPEllipticIntegralTransferStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ r : ℕ, 0 < r →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      steinbergKPCocycle hc ψ n hn hA H 0
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      K.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)) (T : WeylTorus F r),
    (∃ g, IsRegularElliptic g ∧ glCentralizer g = T.val) →
    letI := D.topology
    let L := T.val.comap (projection G)
    let Z := (Subgroup.center G.Extension).subgroupOf L
    let W := (Subgroup.center (GeneralLinear r F)).subgroupOf T.val
    ∀ [MeasurableSpace (T.val ⧸ W)] [BorelSpace (T.val ⧸ W)]
      [MeasurableSpace (L ⧸ Z)] [BorelSpace (L ⧸ Z)]
      (μ : Measure (T.val ⧸ W)) [μ.IsHaarMeasure] (ν : Measure (L ⧸ Z)) [ν.IsHaarMeasure]
      (a : T.val ⧸ W → ℂ) (b : L ⧸ Z → ℂ), Integrable b ν →
      (∀ y : L, b (QuotientGroup.mk y) ≠ 0 →
        IsRegularSemisimple (projection G y.val) ∧ IsGoodCoverElement (projection G) y.val) →
      (∀ t : T.val, IsRegularSemisimple (t.val ^ n) →
        ∃ y : L, projection G y.val = t.val ^ n ∧ b (QuotientGroup.mk y) =
          ((((n : ℝ) / kpCharacterLiftConstant F r n c) ^ 2 : ℝ) : ℂ) * a (QuotientGroup.mk t)) →
      ((μ univ).toReal : ℂ)⁻¹ * (∫ q, a q ∂μ) = ((ν univ).toReal : ℂ)⁻¹ * ∫ q, b q ∂ν

theorem kpEllipticIntegralTransfer : KPEllipticIntegralTransferStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ K G D T hT
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := D.t2Space
  have := localSplit_secondCountableTopology G D
  intro L Z W _ _ _ _ μ _ ν _ a b hb hgood hpow
  have : CompactSpace (T.val ⧸ W) := by
    obtain ⟨g, hg, ht⟩ := hT
    unfold W
    rw [← ht]
    exact compact_ordinary hr g hg
  have : CompactSpace (L ⧸ Z) := by
    obtain ⟨g, hg, ht⟩ := hT
    unfold Z L
    rw [← ht]
    exact compactSpace_ellipticTorusLift_centralQuotient G g D hn hA hr hg
  have : SecondCountableTopology L := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (L ⧸ Z) :=
    Topology.IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  have hclosed : IsClosed (Subgroup.center G.Extension : Set G.Extension) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : IsClosed (Z : Set L) := hclosed.preimage continuous_subtype_val
  obtain ⟨φ, hφ, hf, hi, hv, hs⟩ := kpEllipticPowerMap F n hζ hn hA H hH r hr c hc ψ hψ D T hT
  refine cancel_index μ ν a b φ φ.range.index hf.index_ne_zero
    (kpPowerImageIntegral μ ν φ hφ hf b hb ?_) ?_
  · intro y hy
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective Z y
    by_contra h
    exact hy (hs z (hgood z h).1 (hgood z h).2)
  · filter_upwards [kpTorusRegularPowerAE F r n T μ] with x hx
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨y, hy, he⟩ := hpow t ht
    rw [hv t y hy, he, ← hi, Complex.ofReal_natCast]

end Langlands.KazhdanPatterson
