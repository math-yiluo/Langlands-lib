import Langlands.HarmonicAnalysis.UnitConjugation.LeftRegularAlgebraNorm
import Langlands.Shimura.Unitary.SimilitudeLocalExponentialHaar

/-! # Local congruence volumes for orders in an algebra with involution -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Function MeasureTheory MeasureTheory.Measure Metric Module Set _root_.Topology
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped NNReal ENNReal Pointwise Topology Matrix.Norms.Elementwise

variable {F A : Type*} [NontriviallyNormedField F] [Ring A] [Algebra F A]
    (σ : AlgebraInvolution F A)

/-- In the similitude Lie algebra, the elements lying in the scalar multiple `a • Λ`
of the order. -/
def localOrderLieLattice (Λ : Subring A) (a : F) : Set σ.similitudeLieAlgebra :=
  Subtype.val ⁻¹' (a • (Λ : Set A))

/-- In the similitude group, the elements congruent to one modulo `a • Λ`
whose inverses also satisfy the congruence. -/
def localOrderCongruencePoints (Λ : Subring A) (a : F) : Set σ.similitudes :=
  {g | (σ.underlyingUnit g : A) - 1 ∈ a • (Λ : Set A) ∧
    (σ.underlyingUnit g⁻¹ : A) - 1 ∈ a • (Λ : Set A)}

variable [IsUltrametricDist F] [TopologicalSpace A] [IsModuleTopology F A]
    {I : Type*} [Fintype I] [DecidableEq I]

private theorem order_eq_leftRegular_closedBall [CompleteSpace F]
    (Λ : Subring A) (b : Basis I F A)
    (hΛ : ∀ x : A, x ∈ Λ ↔ ∀ i, ‖b.repr x i‖ ≤ 1) :
    let : NormedRing A := leftRegularNormedRing b
    (Λ : Set A) = closedBall (0 : A) 1 := by
  let : NormedRing A := leftRegularNormedRing b
  have hentry (x : A) (i j : I) : leftRegularMatrix b x i j = b.repr (x * b j) i :=
    LinearMap.toMatrixAlgEquiv_apply b (Algebra.lmul F A x) i j
  have hb (j : I) : b j ∈ Λ := (hΛ _).mpr fun i => by
    classical
    rw [Basis.repr_self, Finsupp.single_apply]
    split <;> simp
  have h₁ (i : I) := (hΛ 1).mp Λ.one_mem i
  ext x
  change x ∈ Λ ↔ x ∈ closedBall (0 : A) 1
  rw [mem_closedBall, dist_zero_right]
  change x ∈ Λ ↔ ‖leftRegularMatrix b x‖ ≤ 1
  rw [Matrix.norm_le_iff zero_le_one]
  simp only [hentry]
  constructor
  · intro hx i j
    exact (hΛ _).mp (Λ.mul_mem hx (hb j)) i
  · intro hx
    apply (hΛ x).mpr
    intro i
    have hsum : ∑ j, b.repr (1 : A) j • (x * b j) = x := by
      simp only [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
    change ‖b.coord i x‖ ≤ 1
    rw [← hsum, _root_.map_sum]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro j _
    rw [map_smul, smul_eq_mul, norm_mul]
    change ‖b.repr (1 : A) j‖ * ‖b.repr (x * b j) i‖ ≤ 1
    simpa only [one_mul] using mul_le_mul (h₁ j) (hx i j) (norm_nonneg _) zero_le_one

variable [CharZero F] [IsTopologicalRing A] [Module.Finite F A] [Nontrivial A]

private theorem exists_orderExponential [CompleteSpace F]
    (Λ : Subring A) (b : Basis I F A)
    (hΛ : ∀ x : A, x ∈ Λ ↔ ∀ i, ‖b.repr x i‖ ≤ 1)
    (U : Set σ.similitudeLieAlgebra) (hU : U ∈ 𝓝 0) :
    ∃ δ > (0 : ℝ), ∀ (a : F), a ≠ 0 → ‖a‖ < δ →
      IsOpen (σ.localOrderLieLattice Λ a) ∧ σ.localOrderLieLattice Λ a ⊆ U ∧
      ∃ e : σ.localOrderLieLattice Λ a ≃ₜ σ.localOrderCongruencePoints Λ a,
        ∀ x, (σ.underlyingUnit (e x).val : A) = NormedSpace.exp (x.val : A) := by
  let : NormedRing A := leftRegularNormedRing b
  let : NormedAlgebra F A := leftRegularNormedAlgebra b
  let : IsUltrametricDist A := leftRegularNormedRing_ultrametric b
  let L := σ.similitudeLieAlgebra
  let : IsUltrametricDist L := IsUltrametricDist.subtype (· ∈ L)
  obtain ⟨ε, hε, hchart⟩ := σ.exists_localSimilitudeExponential
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨min η (min ε 1), lt_min hη (lt_min hε zero_lt_one), fun a ha haδ => ?_⟩
  have hr : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hr₁ : ‖a‖ < 1 := (haδ.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hre : ‖a‖ ≤ ε := (haδ.le.trans (min_le_right _ _)).trans (min_le_left _ _)
  obtain ⟨e, he, _⟩ := hchart ‖a‖ hr hr₁ hre
  have hscaled : a • (Λ : Set A) = closedBall (0 : A) ‖a‖ := by
    rw [order_eq_leftRegular_closedBall Λ b hΛ, smul_closedBall' ha, smul_zero, mul_one]
  have hLie : σ.localOrderLieLattice Λ a = closedBall (0 : L) ‖a‖ := by
    rw [localOrderLieLattice, hscaled]
    rfl
  let K := σ.normSimilitudeCongruence hr.le hr₁
  have hGroup : σ.localOrderCongruencePoints Λ a = (K : Set σ.similitudes) := by
    ext g
    simp only [localOrderCongruencePoints, mem_ofPred_eq, hscaled, mem_closedBall, dist_zero_right]
    change g ∈ K ∧ g⁻¹ ∈ K ↔ g ∈ K
    exact ⟨And.left, fun hg => ⟨hg, K.inv_mem hg⟩⟩
  refine ⟨hLie ▸ ?_, hLie ▸ ?_, ?_⟩
  · exact IsUltrametricDist.isOpen_closedBall (0 : L) hr.ne'
  · exact (closedBall_subset_ball (haδ.trans_le (min_le_left _ _))).trans hηU
  · let e' := (Homeomorph.setCongr hLie).trans (e.trans (Homeomorph.setCongr hGroup.symm))
    exact ⟨e', fun x => he ((Homeomorph.setCongr hLie) x)⟩

variable [ProperSpace F]
    [MeasurableSpace σ.similitudeLieAlgebra] [BorelSpace σ.similitudeLieAlgebra]
    [MeasurableSpace σ.similitudes] [BorelSpace σ.similitudes]

/-- For sufficiently small nonzero scalars `a`, the exponential identifies the Lie
lattice of `a • Λ` with its principal congruence subgroup. The ratio of their given
group and additive Haar measures is independent of the order and scalar. -/
theorem exists_localOrderExponentialVolume
    (μ : Measure σ.similitudeLieAlgebra) [μ.IsAddHaarMeasure]
    (μG : Measure σ.similitudes) [μG.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧
      ∀ (Λ : Subring A) (b : Basis I F A)
        (_ : ∀ x : A, x ∈ Λ ↔ ∀ i, ‖b.repr x i‖ ≤ 1),
        ∃ δ > (0 : ℝ), ∀ (a : F), a ≠ 0 → ‖a‖ < δ →
          ∃ e : σ.localOrderLieLattice Λ a ≃ₜ σ.localOrderCongruencePoints Λ a,
            (∀ x, (σ.underlyingUnit (e x).val : A) = NormedSpace.exp (x.val : A)) ∧
            μG (σ.localOrderCongruencePoints Λ a) =
              (c : ℝ≥0∞) * μ (σ.localOrderLieLattice Λ a) := by
  classical
  let b₀ := Module.finBasis F A
  let : NormedRing A := leftRegularNormedRing b₀
  let : NormedAlgebra F A := leftRegularNormedAlgebra b₀
  let : IsUltrametricDist A := leftRegularNormedRing_ultrametric b₀
  obtain ⟨ε, hε, hchart⟩ := σ.exists_localSimilitudeExponentialHaar μ μG
  let r := min ε 1 / 2
  have hpos : 0 < min ε 1 := lt_min hε zero_lt_one
  have hr : 0 < r := half_pos hpos
  have hr₁ : r < 1 := (half_lt_self hpos).trans_le (min_le_right _ _)
  have hre : r ≤ ε := (half_lt_self hpos).le.trans (min_le_left _ _)
  obtain ⟨e, he, c, hc, hμ⟩ := hchart r hr hr₁ hre
  let L := σ.similitudeLieAlgebra
  let D := closedBall (0 : L) r
  let K := σ.normSimilitudeCongruence hr.le hr₁
  refine ⟨c, hc, fun Λ b hΛ => ?_⟩
  obtain ⟨δ, hδ, hδchart⟩ := σ.exists_orderExponential Λ b hΛ D (closedBall_mem_nhds 0 hr)
  refine ⟨δ, hδ, fun a ha haδ => ?_⟩
  obtain ⟨hOpen, hUD, e', he'⟩ := hδchart a ha haδ
  refine ⟨e', he', ?_⟩
  let U := σ.localOrderLieLattice Λ a
  let V := σ.localOrderCongruencePoints Λ a
  let jD : D → L := Subtype.val
  let jK : K → σ.similitudes := Subtype.val
  let Q : Set D := jD ⁻¹' U
  have hQ : MeasurableSet Q := measurable_subtype_coe hOpen.measurableSet
  have hjD : MeasurableEmbedding jD := MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  have hjK : MeasurableEmbedding jK :=
    (σ.isOpen_normSimilitudeCongruence hr hr₁).isOpenEmbedding_subtypeVal.measurableEmbedding
  have hMatch (x : U) : jK (e ⟨x.val, hUD x.property⟩) = (e' x).val := by
    apply σ.underlyingUnit_injective (algebraMap F A).injective
    apply Units.ext
    exact (he ⟨x.val, hUD x.property⟩).trans (he' x).symm
  have hImK : jK '' (e '' Q) = V := by
    rw [image_image]
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      let y : U := ⟨x.val, hx⟩
      change jK (e ⟨y.val, hUD y.property⟩) ∈ V
      rw [hMatch y]
      exact (e' y).property
    · intro hg
      obtain ⟨x, hx⟩ := e'.surjective ⟨g, hg⟩
      exact ⟨⟨x.val, hUD x.property⟩, x.property, (hMatch x).trans (congrArg Subtype.val hx)⟩
  have hImD : jD '' Q = U := image_preimage_eq_of_subset (by rwa [Subtype.range_coe])
  have heQ : MeasurableSet (e '' Q) := e.toMeasurableEquiv.measurableSet_image.mpr hQ
  change μG.comap jK = c • σ.similitudeHaarInChart e μ at hμ
  have hMass := congrArg (fun m : Measure K => m (e '' Q)) hμ
  change (μG.comap jK) (e '' Q) = (c • (μ.comap jD).map e) (e '' Q) at hMass
  rw [hjK.comap_apply, hImK, coe_nnreal_smul_apply, map_apply e.continuous.measurable heQ,
    preimage_image_eq _ e.injective, hjD.comap_apply, hImD] at hMass
  exact hMass

end Langlands.Shimura.AlgebraInvolution
