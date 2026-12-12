import Langlands.Representation.Archimedean.CoverJacquetFrobeniusEmbedding
import Langlands.Representation.Archimedean.CoverInducedCompactHaar

/-! # The compact-finite adjoint of the covered Frobenius embedding -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped ContDiff Manifold InnerProductSpace MonoidAlgebra

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem range_eq_finiteDual
    {K V U : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {s : Representation ℂ K V} (t : Representation ℂ K U)
    (hV : Langlands.Representation.HasContinuousFiniteOrbits s)
    (ha : IsAdmissibleGKModule s) (hU : ∀ u, FiniteVectors.IsFiniteVector t u)
    (F : U →ₗ⋆[ℂ] Module.Dual ℂ V) (hF : ∀ k u, F (t k u) = s.dual k (F u))
    (hsep : ∀ v, (∀ u, F u v = 0) → v = 0) :
    LinearMap.range F = (FiniteVectors.subrepresentation s.dual).toSubmodule := by
  let : IsSemisimpleModule ℂ[K] s.asModule := KFiniteDual.isSemisimpleModule hV.1 hV.2
  let W : Subrepresentation s.dual := {
    toSubmodule := LinearMap.range F
    apply_mem_toSubmodule k _ := by
      rintro ⟨u, rfl⟩
      exact ⟨t k u, hF k u⟩ }
  have hW : ∀ f ∈ W, FiniteVectors.IsFiniteVector s.dual f := by
    rintro _ ⟨u, rfl⟩
    have : Module.Finite ℂ (FiniteVectors.orbitSpan t u) := hU u
    change Module.Finite ℂ (FiniteVectors.orbitSpan s.dual (F u))
    have he : (FiniteVectors.orbitSpan t u).map F = FiniteVectors.orbitSpan s.dual (F u) := by
      unfold FiniteVectors.orbitSpan
      rw [Submodule.map_span, ← Set.range_comp]
      congr 2
      exact funext fun k => hF k u
    rw [← he]
    infer_instance
  refine le_antisymm hW fun f hf => ?_
  exact KFiniteDual.mem_of_separating (KFiniteDual.finiteDimensional_block hV.1 hV.2 ha) W hW
    (fun v hv => hsep v fun u => hv (F u) (LinearMap.mem_range_self F u)) hf

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)

local notation "K" => R.coverMaximalCompact p
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "s" => R.coverCompactFiniteKAction p hp π
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "W" => (inducedFamilyKFinite p P d.inducing.action : Type _)
local notation "t" => inducedFamilyKFiniteAction p P d.inducing.action

private def hilbertDualMap : V →ₗ⋆[ℂ] Module.Dual ℂ V :=
  (LinearMap.dualMap j).comp ((innerₛₗ ℂ).comp j)

omit [IsTopologicalGroup E] in
private theorem hilbertDualMap_injective : Injective (hilbertDualMap (R := R) (hp := hp) (π := π)) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) v
  exact Subtype.ext (Subtype.ext (inner_self_eq_zero.mp h))

private theorem hilbertDualMap_compact (a : K) (u : V) :
    hilbertDualMap (s a u) = (s).dual a (hilbertDualMap u) := by
  ext v
  change ⟪π.action (a : E) (j u), j v⟫_ℂ = ⟪j u, π.action (↑a⁻¹ : E) (j v)⟫_ℂ
  rw [← π.unitary (a : E) (j u) (π.action (↑a⁻¹ : E) (j v))]
  congr 1
  change j v = (π.action (a : E) * π.action ((a : E)⁻¹)) (j v)
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

variable [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure] (hP : IsMinimalParabolicPair P)

local notation "B" => d.frobeniusCompactFinite ν μ hP

private def compactFiniteHaar : W →ₗ[ℂ] Lp d.inducing.Space 2 ν := by
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : SecondCountableTopology G := R.secondCountableTopology
  let : SecondCountableTopology E := hp.secondCountableTopology
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set E)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  exact (inducedFamilyCompactToLp p P hp d.inducing.action ν).toLinearMap.comp
    (inducedFamilyKFinite p P d.inducing.action).subtype

omit [IsProbabilityMeasure ν] in
private theorem compactFiniteHaar_injective : Injective (d.compactFiniteHaar ν) := by
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : SecondCountableTopology G := R.secondCountableTopology
  let : SecondCountableTopology E := hp.secondCountableTopology
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set E)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  exact (inducedFamilyCompactToLp_injective p P hp d.inducing.action ν).comp Subtype.val_injective

private def frobeniusHaarDualMap : W →ₗ⋆[ℂ] Module.Dual ℂ V :=
  ((d.compactFiniteHaar ν).comp B).dualMap.comp ((innerₛₗ ℂ).comp (d.compactFiniteHaar ν))

private theorem frobeniusHaarDualMap_apply (w : W) (v : V) :
    d.frobeniusHaarDualMap ν μ hP w v = ∫ a : K, ⟪w.val a, (B v).val a⟫_ℂ ∂ν := by
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : SecondCountableTopology G := R.secondCountableTopology
  let : SecondCountableTopology E := hp.secondCountableTopology
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set E)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  let f (z : W) : C(K, d.inducing.Space) := inducedFamilyCompactRightWord p P hp d.inducing.action [] z.val
  change ⟪ContinuousMap.toLp 2 ν ℂ (f w), ContinuousMap.toLp 2 ν ℂ (f (B v))⟫_ℂ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν (f w),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν (f (B v))] with a hw hv
  rw [hw, hv]
  simp only [f, inducedFamilyCompactRightWord_nil_apply]

private theorem frobeniusHaarDualMap_compact (a : K) (w : W) :
    d.frobeniusHaarDualMap ν μ hP (t a w) = (s).dual a (d.frobeniusHaarDualMap ν μ hP w) := by
  ext v
  rw [KFiniteDual.dual_apply_apply, frobeniusHaarDualMap_apply, frobeniusHaarDualMap_apply,
    d.frobeniusCompactFinite_compact]
  change (∫ b : K, ⟪w.val (a⁻¹ * b), (B v).val b⟫_ℂ ∂ν) =
    ∫ b : K, ⟪w.val b, (B v).val (a⁻¹⁻¹ * b)⟫_ℂ ∂ν
  simpa only [inv_inv, mul_inv_cancel_left] using
    integral_mul_left_eq_self (μ := ν) (fun b : K => ⟪w.val b, (B v).val (a * b)⟫_ℂ) a⁻¹

include ν μ in
private theorem hasContinuousFiniteOrbits_coverCompactFiniteKAction :
    Langlands.Representation.HasContinuousFiniteOrbits s := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : SecondCountableTopology G := R.secondCountableTopology
  let : T2Space E := hp.t2Space
  let : SecondCountableTopology E := hp.secondCountableTopology
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  exact π.hasContinuousFiniteOrbits_compactFiniteSmoothAction I ν μ

omit [MeasurableSpace E] [BorelSpace E] in
private theorem isAdmissibleGKModule_coverCompactFiniteKAction : IsAdmissibleGKModule s := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  exact π.isAdmissibleGKModule_compactFiniteSmoothAction I

private theorem range_frobeniusHaarDualMap_eq :
    LinearMap.range (d.frobeniusHaarDualMap ν μ hP) =
      LinearMap.range (hilbertDualMap (R := R) (hp := hp) (π := π)) := by
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  have hV := hasContinuousFiniteOrbits_coverCompactFiniteKAction (R := R) (hp := hp) (π := π) ν μ
  have ha := isAdmissibleGKModule_coverCompactFiniteKAction (R := R) (hp := hp) (π := π)
  have hW (w : W) : FiniteVectors.IsFiniteVector t w := by
    let T := FiniteVectors.inclusion (inducedFamilyCompactAction p P d.inducing.action)
    exact (FiniteVectors.isFiniteVector_map_iff T (FiniteVectors.inclusion_injective _) w).mp w.property
  rw [range_eq_finiteDual t hV ha hW _ (d.frobeniusHaarDualMap_compact ν μ hP),
    range_eq_finiteDual s hV ha hV.1 _ hilbertDualMap_compact]
  · intro v hv
    have hz : j v = 0 := inner_self_eq_zero.mp (hv v)
    exact Subtype.ext (Subtype.ext hz)
  · intro v hv
    have hz : d.compactFiniteHaar ν (B v) = 0 := inner_self_eq_zero.mp (hv (B v))
    exact (d.frobeniusCompactFinite_injective ν μ hP) <| d.compactFiniteHaar_injective ν <|
      by simpa only [map_zero] using hz

/-- The linear adjoint with respect to the compact Haar and Hilbert pairings. -/
def frobeniusAdjoint : W →ₗ[ℂ] V :=
  (LinearEquiv.ofInjective hilbertDualMap hilbertDualMap_injective).symm.toLinearMap.comp
    ((d.frobeniusHaarDualMap ν μ hP).codRestrict (LinearMap.range hilbertDualMap)
      fun w => d.range_frobeniusHaarDualMap_eq ν μ hP ▸ LinearMap.mem_range_self _ w)

private theorem hilbertDualMap_frobeniusAdjoint (w : W) :
    hilbertDualMap (d.frobeniusAdjoint ν μ hP w) = d.frobeniusHaarDualMap ν μ hP w :=
  LinearEquiv.ofInjective_symm_apply _ (h := hilbertDualMap_injective) _

/-- The adjoint realizes the compact Haar pairing against Frobenius vectors. -/
theorem inner_frobeniusAdjoint (w : W) (v : V) :
    ⟪j (d.frobeniusAdjoint ν μ hP w), j v⟫_ℂ = ∫ a : K, ⟪w.val a, (B v).val a⟫_ℂ ∂ν := by
  change hilbertDualMap (d.frobeniusAdjoint ν μ hP w) v = _
  rw [hilbertDualMap_frobeniusAdjoint, frobeniusHaarDualMap_apply]

/-- The compact-finite Frobenius adjoint is surjective. -/
theorem frobeniusAdjoint_surjective : Surjective (d.frobeniusAdjoint ν μ hP) := by
  intro v
  have hv : hilbertDualMap v ∈ LinearMap.range (d.frobeniusHaarDualMap ν μ hP) :=
    (d.range_frobeniusHaarDualMap_eq ν μ hP).symm ▸ LinearMap.mem_range_self _ v
  obtain ⟨w, hw⟩ := hv
  exact ⟨w, hilbertDualMap_injective ((d.hilbertDualMap_frobeniusAdjoint ν μ hP w).trans hw)⟩

/-- The compact-finite Frobenius adjoint commutes with the lifted compact group. -/
theorem frobeniusAdjoint_compact (a : K) (w : W) :
    d.frobeniusAdjoint ν μ hP (t a w) = s a (d.frobeniusAdjoint ν μ hP w) := by
  apply hilbertDualMap_injective
  rw [hilbertDualMap_compact, hilbertDualMap_frobeniusAdjoint, hilbertDualMap_frobeniusAdjoint,
    frobeniusHaarDualMap_compact]

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
