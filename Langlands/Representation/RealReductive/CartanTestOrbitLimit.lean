import Langlands.Representation.RealReductive.CartanOrbitalMeasureTransport
import Langlands.Representation.RealReductive.CartanFourierCoefficientAnalytic
import Langlands.Representation.RealReductive.RegularCartanIncidence
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.CartanSubgroupRegular
import Langlands.Representation.RealReductive.EllipticCartanPhase
import Langlands.Representation.RealReductive.CompactCartanTestReductionStatement
import Langlands.Analysis.Local.CompactFactorizationHaar

/-! # Pointwise convergence on regular Cartan orbits -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

open RealReductiveGroup Filter Set
open scoped _root_.Topology
open private subgroupOfContinuousEquiv from
  Langlands.Representation.RealReductive.CartanOrbitalMeasureTransport
open private continuous_of_smooth_zeroGroup from
  Langlands.Representation.RealReductive.CartanFourierCoefficientAnalytic

private theorem compact_of_finite_cosets {B : Type*} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] (E : Subgroup B) [CompactSpace E] [Finite (B ⧸ E)] :
    CompactSpace B := by
  let S (x : B ⧸ E) := (fun e : E => x.out * (e : B)) '' univ
  have he : univ = ⋃ x, S x := by
    refine Set.eq_univ_of_forall (s := ⋃ x, S x) (fun b => ?_) |>.symm
    refine mem_iUnion.mpr ⟨(b : B ⧸ E), ?_⟩
    have hb : (b : B ⧸ E).out⁻¹ * b ∈ E := QuotientGroup.eq.mp (Quotient.out_eq _)
    exact ⟨⟨_, hb⟩, mem_univ _, mul_inv_cancel_left _ _⟩
  refine ⟨?_⟩
  rw [he]
  exact isCompact_iUnion (f := S) fun x => isCompact_univ.image
    (continuous_const.mul continuous_subtype_val)

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
  (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsEllipticCartan 𝔥)
  (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
  (μL : Measure (R.cartanSubgroup 𝔥)) [μL.IsHaarMeasure] [IsMulRightInvariant μL]
  (νL : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
  (hνL : IsCompatible (R.cartanSubgroup 𝔥) μ μL νL)

include hR h𝔥 μ μL hνL in
private theorem cartan_orbit_weight (hw : RegularOrbitalWeightIntegrableStatement R)
    (γ : R.zeroGroup) (hγ : γ ∈ R.cartanSubgroup 𝔥) (hreg : R.IsRegular (γ : G)) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ W : LeftQuotient (R.cartanSubgroup 𝔥) → ℝ, Integrable W νL ∧
      ∀ x : R.zeroGroup, W (Quotient.mk _ x) = sphericalXi d ((x⁻¹ * γ * x : R.zeroGroup) : G) *
        (1 + R.cartanLength ((x⁻¹ * γ * x : R.zeroGroup) : G)) ^ (-r) := by
  have hI := connectedRealPointsInnerType 𝔸 G R hR
  have hle : R.cartanSubgroup 𝔥 ≤ Subgroup.centralizer {γ} := fun _ hy =>
    Subgroup.mem_centralizer_singleton_iff.mpr (R.commute_of_mem_cartanSubgroup hR h𝔥.1.1 hy hγ).eq
  have hindex : (R.cartanSubgroup 𝔥).relIndex (Subgroup.centralizer {γ}) ≠ 0 := by
    rw [R.eq_fixedSubalgebra_of_mem_cartanSubgroup hR hreg h𝔥.1.1 hγ]
    exact R.relIndex_cartanSubgroup_fixedSubalgebra_ne_zero hR hreg
  let L := R.cartanSubgroup 𝔥
  let Z := twistedCentralizer (MonoidHom.id R.zeroGroup) γ
  have hZeq : Z = Subgroup.centralizer {γ} := twistedCentralizer_id γ
  have hLZ : L ≤ Z := hZeq ▸ hle
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let : IsMulRightInvariant μ :=
    R.isMulRightInvariant_zeroGroup_haar (connectedRealPointsInnerType 𝔸 G R hR) μ
  have hLc : IsClosed (L : Set R.zeroGroup) := R.isClosed_cartanSubgroup 𝔥
  have hZc : IsClosed (Z : Set R.zeroGroup) := by
    rw [hZeq]
    exact Set.isClosed_centralizer _
  let : LocallyCompactSpace L := hLc.locallyCompactSpace
  let : SecondCountableTopology L := TopologicalSpace.Subtype.secondCountableTopology _
  let : LocallyCompactSpace Z := hZc.locallyCompactSpace
  let : SecondCountableTopology Z := TopologicalSpace.Subtype.secondCountableTopology _
  let E := L.subgroupOf Z
  let e : E ≃ₜ* L := subgroupOfContinuousEquiv hLZ
  have hEc : IsClosed (E : Set Z) := hLc.preimage continuous_subtype_val
  let : LocallyCompactSpace E := hEc.locallyCompactSpace
  let : SecondCountableTopology E := TopologicalSpace.Subtype.secondCountableTopology _
  let μE : Measure E := Measure.map e.symm μL
  let : μE.IsHaarMeasure := e.symm.isHaarMeasure_map (μ := μL)
  let : IsMulRightInvariant μE := isMulRightInvariant_map e.symm μL
  have hμE : MeasurePreserving e μE μL := by
    refine ⟨e.continuous.measurable, ?_⟩
    change (μL.map (e.symm : L → E)).map (e : E → L) = μL
    have heM : Measurable (e : E → L) := e.continuous.measurable
    have hesM : Measurable (e.symm : L → E) := e.symm.continuous.measurable
    rw [Measure.map_map heM hesM, show (e : E → L) ∘ (e.symm : L → E) = id from
      funext e.apply_symm_apply, Measure.map_id]
  let : MeasurableSpace (LeftQuotient E) := borel _
  let : BorelSpace (LeftQuotient E) := ⟨rfl⟩
  have hEindex : E.index ≠ 0 := by
    change L.relIndex Z ≠ 0
    simpa only [hZeq] using hindex
  let : Finite (Z ⧸ E) := Subgroup.index_ne_zero_iff_finite.mp hEindex
  let : CompactSpace L := isCompact_iff_compactSpace.mp
    (isCompact_cartanSubgroup_of_isEllipticCartan hI h𝔥)
  let : CompactSpace E := e.toHomeomorph.symm.compactSpace
  let : CompactSpace Z := compact_of_finite_cosets E
  let μZ : Measure Z := haar
  let : IsMulRightInvariant μZ := Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace μZ
  obtain ⟨νZ,hνZ⟩ := compatibleMeasureExists Z hZc μ μZ
  obtain ⟨νE,hνE⟩ := compatibleMeasureExists E hEc μZ μE
  let : Finite (LeftQuotient E) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel E).symm
  let : νE.Regular := hνE.regular
  have hfinite : νE Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  let p := leftQuotientProjection hLZ
  have hmap : νL.map p = νE Set.univ • νZ :=
    IsCompatible.map_leftQuotientProjection hLZ hZc hLc hμE hνZ hνL hνE hfinite
  obtain ⟨r, hr, hweight⟩ := hw hI d μ inferInstance γ hreg
  let W := twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ
    (fun g : R.zeroGroup => sphericalXi d (g : G) * (1 + R.cartanLength (g : G)) ^ (-r))
  have hi : Integrable W νZ := hweight ⟨μZ, νZ, hνZ⟩
  have hm : Integrable W (νL.map p) := by rw [hmap]; exact hi.smul_measure hfinite
  exact ⟨r,hr,W ∘ p,hm.comp_measurable (continuous_leftQuotientProjection hLZ).measurable,
    fun _ => rfl⟩

local notation "S" => R.rhoCoverRegularSet 𝔥 P
local notation "q" => schwartzSeminormFamily d
local notation "L" => fun f : schwartzSubmodule d => R.invariantIntegral 𝔥 P νL (Subtype.val f)

set_option maxHeartbeats 600000 in
include hR h𝔥 μ μL hνL in
/-- At each regular point, the invariant integral is additive under subtraction
and is sequentially continuous for convergence in the Schwartz seminorms. -/
theorem invariantIntegral_regular_limit (hw : RegularOrbitalWeightIntegrableStatement R)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (x : R.rhoCover 𝔥 P) (hx : x ∈ S) :
    (∀ f g, L f x - L g x = L (f - g) x) ∧
    ∀ (f : schwartzSubmodule d) (a : ℕ → schwartzSubmodule d),
      (∀ i, Tendsto (fun j => q i (a j - f)) atTop (𝓝 0)) →
        Tendsto (fun j => L (a j) x) atTop (𝓝 (L f x)) := by
  let γ : R.zeroGroup := x.val.1.val
  have hreg : R.IsRegular (γ : G) := isRegular_of_mem_rhoCoverRegularSet hR h𝔥.1 hP
    (fun _ => R.finrank_cartanRootSpace_eq_one h𝔥.1) hx
  have hle : R.cartanSubgroup 𝔥 ≤ Subgroup.centralizer {γ} := fun _ hy =>
    Subgroup.mem_centralizer_singleton_iff.mpr
      (R.commute_of_mem_cartanSubgroup hR h𝔥.1.1 hy x.val.1.2).eq
  obtain ⟨r, hr, W, hW, hval⟩ := cartan_orbit_weight hR h𝔥 d μ μL νL hνL hw γ x.val.1.2 hreg
  let O (f : schwartzSubmodule d) := centralizingOrbitFunction (R.cartanSubgroup 𝔥) γ f.val
  let B := q ([], [], ⟨r,hr⟩)
  have hbound (f : schwartzSubmodule d) (y) : ‖O f y‖ ≤ B f * W y := by
    induction y using Quotient.inductionOn with
    | h z =>
      unfold O
      rw [centralizingOrbitFunction_mk hle, hval]
      exact HarishChandraSchwartz.norm_le_of_nu
        (fun g : R.zeroGroup => sphericalXi_pos d (g : G)) (fun g => R.cartanLength_nonneg (g : G))
        (((mem_schwartzSubmodule_iff.mp f.2).2 [] [] r hr).ne) (z⁻¹ * γ * z)
  have hi (f : schwartzSubmodule d) : Integrable (O f) νL := by
    have hc : Continuous (O f) := by
      apply (leftQuotient_isOpenQuotientMap (R.cartanSubgroup 𝔥)).isQuotientMap.continuous_iff.mpr
      have he : O f ∘ leftQuotientMap (R.cartanSubgroup 𝔥) =
          fun z : R.zeroGroup => f.val (z⁻¹ * γ * z) :=
        funext fun z => centralizingOrbitFunction_mk hle f.val z
      rw [he]
      exact (continuous_of_smooth_zeroGroup (mem_schwartzSubmodule_iff.mp f.2).1).comp
        ((continuous_id.inv.mul continuous_const).mul continuous_id)
    exact (hW.const_mul (B f)).mono' hc.aestronglyMeasurable (Eventually.of_forall (hbound f))
  let J (f : schwartzSubmodule d) := ∫ y, O f y ∂νL
  have hsub (f g : schwartzSubmodule d) : J f - J g = J (f - g) := by
    unfold J
    rw [← integral_sub (hi f) (hi g)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    induction y using Quotient.inductionOn with
    | h z =>
      simp only [O, centralizingOrbitFunction_mk hle]
      rfl
  let c := (R.realRootSign 𝔥 P x.val.1 : ℂ) * R.weylDenominator 𝔥 P x
  change (∀ f g, c * J f - c * J g = c * J (f - g)) ∧ _
  refine ⟨fun f g => by rw [← mul_sub, hsub], ?_⟩
  intro f a ha
  change Tendsto (fun j => c * J (a j)) atTop (𝓝 (c * J f))
  apply Tendsto.const_mul
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun j => B (a j - f) * ∫ y, W y ∂νL) atTop (𝓝 0) := by
    simpa using (ha ([], [], ⟨r,hr⟩)).mul_const (∫ y, W y ∂νL)
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) ht
  rw [hsub, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (hi _).norm (hW.const_mul _) (hbound _))

end Langlands.RealReductive
