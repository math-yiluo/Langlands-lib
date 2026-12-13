import Langlands.Representation.Archimedean.CoverRayleighWords
import Langlands.Representation.Archimedean.CoverSchwartzPreimagesFrobeniusReduction

/-! # Holomorphic Schwartz preimages on finite central covers -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function MeasureTheory MeasureTheory.Measure TopologicalSpace Langlands.Archimedean
open scoped _root_.Topology

namespace Langlands.RealReductive

private theorem fin_expansion {ι Z : Type*} [AddCommMonoid Z] [Module ℂ Z]
    {f : ι → Z} {A : Z} (h : A ∈ Submodule.span ℂ (Set.range f)) :
    ∃ (n : ℕ) (w : Fin n → ι) (c : Fin n → ℂ), A = ∑ i, c i • f (w i) := by
  classical
  obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  let e := (Fintype.equivFin ↥b.support).symm
  refine ⟨_, fun i => (e i).val, fun i => b (e i).val, ?_⟩
  rw [← hb, Finsupp.sum, ← Finset.sum_attach b.support]
  exact (e.sum_comp fun i => b i.val • f i.val).symm

private theorem norm_combination {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {n : ℕ} (x : PiLp 2 (fun _ : Fin n => H)) (c : Fin n → ℂ) :
    ‖∑ i, c i • x i‖ ≤ (∑ i, ‖c i‖) * ‖x‖ := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)

namespace RealReductiveGroup.CoverJacquetEigenquotient


attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 1100] Module.complexToReal NormedSpace.complexToReal

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)
  [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure] (hP : IsMinimalParabolicPair P)
  [CompactSpace (R.coverMaximalCompact p)] [SecondCountableTopology (R.coverMaximalCompact p)]

local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "σ" => R.coverCompactFiniteKAction p hp π
local notation "W" => R.coverInverseWord p hp π
local notation "J" => ContinuousMap.toLp (E := d.inducing.Space) 2 ν ℂ
local notation "L" => d.rayleighTest ν μ

private theorem test_eq_sum (A : Module.End ℂ V) (hA : ∀ k, Commute (σ k) A)
    {n : ℕ} (w : Fin n → List ↥R.realKAlgebra) (c : Fin n → ℂ)
    (he : A = ∑ i, c i • W (w i)) (v : V) :
    L (A v) = ∑ i, c i • (d.frobeniusCompactDerivativeTests ν μ hP w v) i := by
  change J (d.frobeniusCompactTest ν μ (A v)) =
    ∑ i, c i • J (R.coverCompactRightWordDerivative p (w i) (d.frobeniusCompactTest ν μ v))
  simp only [← map_smul, ← _root_.map_sum]
  apply congrArg J
  refine ContinuousMap.ext fun k => ?_
  have ha : σ k⁻¹ (A v) = A (σ k⁻¹ v) := DFunLike.congr_fun (hA k⁻¹).eq v
  rw [d.frobeniusCompactTest_apply, d.compactFrobenius_apply, ha, he]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, _root_.map_sum, map_smul,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, d.rightWord_frobeniusCompactTest ν μ hP]

/-- The compact derivative tests control the original Hilbert norm. -/
theorem exists_frobeniusCompactDerivative_bound (hR : R.IsInnerType) :
    ∃ (n : ℕ) (w : Fin n → List ↥R.realKAlgebra) (C : ℝ),
      ∀ v, ‖j v‖ ≤ C * ‖d.frobeniusCompactDerivativeTests ν μ hP w v‖ := by
  obtain ⟨N, Y, s, hY⟩ := InfinitesimalBound.IsAdapted.exists (R := R)
  obtain ⟨m, C, hC, h⟩ := d.exists_rayleighTest_power_bound ν μ hP hR hY
  let A : Module.End ℂ V := (1 + R.coverRayleighLaplacian p hp π Y) ^ m
  have ha (k) : Commute (σ k) A :=
    ((Commute.one_right (σ k)).add_right (coverRayleighLaplacian_commute hY k)).pow_right m
  obtain ⟨n, w, c, he⟩ := fin_expansion
    (shiftedPower_mem_coverInverseWord_span (π := π) (hp := hp) ν μ hR hP hY m)
  refine ⟨n, w, C * (∑ i, ‖c i‖), fun v => (h v).trans ?_⟩
  rw [mul_assoc, test_eq_sum d ν μ hP A ha w c he v]
  exact mul_le_mul_of_nonneg_left (norm_combination _ c) hC.le

/-- Smooth Frobenius surjectivity for a full pair, with no restriction on the
exponent of the Jacquet eigenquotient. -/
theorem surjective_frobeniusSmoothLift [SecondCountableTopology E] (hR : R.IsInnerType)
    {Q : ParabolicPair R} (hQ : Q.splitPart = ⊥) (hM : Q.coverM p = ⊤) :
    Surjective (d.frobeniusSmoothLift ν μ hP hR hQ) := by
  obtain ⟨_, w, C, h⟩ := d.exists_frobeniusCompactDerivative_bound ν μ hP hR
  exact d.surjective_frobeniusSmoothLift_of_derivativeBound ν μ hP hR hQ hM w C h

end RealReductiveGroup.CoverJacquetEigenquotient
namespace ParabolicPair


variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G)

local notation "M" => P.coverM p
local notation "q" => subgroupCover p P.zeroLeviSubgroup
local notation "Full" => P.zeroLeviFullParabolic
local notation "K" => P.zeroLevi.coverMaximalCompact q

/-- Apply the Frobenius quotient on the covering Levi in a minimal refinement. -/
theorem hasHolomorphicSchwartzPreimages
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (σ : P.coverM p →* (V →L[ℂ] V))
    (hInner : R.IsInnerType) (hp : IsFiniteCentralCover p)
    (hσ : IsAdmissibleUnitaryInducingData p P σ) :
    HasHolomorphicSchwartzPreimages p P σ := by
  obtain ⟨S, h⟩ := exists_minimal_refinement P
  let hq := hp.subgroupCover P.zeroLeviSubgroup
  let T₀ := zeroLeviRefinement h
  let : T2Space ↥P.zeroLeviSubgroup := P.zeroLevi.t2Space
  let : LocallyCompactSpace ↥P.zeroLeviSubgroup := P.zeroLevi.locallyCompactSpace
  let : SecondCountableTopology ↥P.zeroLeviSubgroup := P.zeroLevi.secondCountableTopology
  let : T2Space ↥(P.zeroLeviSubgroup.comap p) := hq.t2Space
  let : LocallyCompactSpace ↥(P.zeroLeviSubgroup.comap p) := hq.locallyCompactSpace
  let : SecondCountableTopology ↥(P.zeroLeviSubgroup.comap p) := hq.secondCountableTopology
  let : SecondCountableTopology ↥K := Topology.IsInducing.subtypeVal.secondCountableTopology
  let : MeasurableSpace ↥(P.zeroLeviSubgroup.comap p) := borel _
  let : BorelSpace ↥(P.zeroLeviSubgroup.comap p) := ⟨rfl⟩
  let : CompactSpace ↥K :=
    isCompact_iff_compactSpace.mp (P.zeroLevi.isCompact_coverMaximalCompact q hq)
  let ν : Measure ↥K := haarMeasure (⊤ : PositiveCompacts ↥K)
  let : ν.IsHaarMeasure := isHaarMeasure_haarMeasure _
  let : IsProbabilityMeasure ν :=
    Langlands.HarmonicAnalysis.Distribution.RenardHecke.isProbabilityMeasure_haarMeasure_top
  let μ : Measure ↥(P.zeroLeviSubgroup.comap p) := Measure.haar
  let : μ.IsHaarMeasure := inferInstanceAs (IsHaarMeasure Measure.haar)
  have hK : K = inducingCompact p P := by
    ext m
    change q m ∈ P.zeroLevi.maximalCompact ↔ (m : E) ∈ R.coverMaximalCompact p
    rw [P.zeroLevi_maximalCompact]
    rfl
  let π : IrreducibleUnitaryHilbertRepresentation M K :=
    { Space := V
      action := σ
      continuous_action := hσ.1
      unitary := fun g x y =>
        (⟨(σ g).toLinearMap, hσ.2.2.2 g⟩ : V →ₗᵢ[ℂ] V).inner_map_map x y
      irreducible := hσ.2.1
      admissible := hK.symm ▸ hσ.2.2.1 }
  have hInnerM : P.zeroLevi.IsInnerType :=
    P.zeroLevi_isInnerType (P.leviGroup_isInnerType adjointTorusCentralizerStatement hInner)
  have hmin : T₀.IsMinimal := isMinimal_zeroLeviRefinement h
  have hT : IsMinimalParabolicPair T₀ := (isMinimal_iff_isMinimalParabolicPair T₀).mp hmin
  obtain ⟨d⟩ := RealReductiveGroup.nonempty_coverJacquetEigenquotient.{_, _, _, _, 0}
    P.zeroLevi q hq π T₀ ν μ hInnerM hmin
  exact hasHolomorphicSchwartzPreimages_of_frobeniusSurjection p h hp π ν μ hT hInnerM d
    (d.surjective_frobeniusSmoothLift ν μ hT hInnerM
      (Q := Full) rfl (P.zeroLeviFullParabolic_coverM p))

end ParabolicPair
end Langlands.RealReductive

namespace Langlands.Archimedean

/-- Bernstein–Krötz Theorem 11.6 with a compact-finite generator on finite central covers. -/
theorem holomorphicSchwartzPreimagesStatement : HolomorphicSchwartzPreimagesStatement := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R E _ _ _ p P V _ _ _ σ hR hp hσ
  exact RealReductive.ParabolicPair.hasHolomorphicSchwartzPreimages p σ hR hp hσ

end Langlands.Archimedean
