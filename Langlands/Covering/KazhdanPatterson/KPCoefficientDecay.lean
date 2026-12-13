import Langlands.Covering.KazhdanPatterson.KPCartanHeight
import Langlands.Covering.KazhdanPatterson.KPCartanWeights
import Langlands.Covering.KazhdanPatterson.KPCoefficientMajorant
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSquareIntegrableDecayProof
import Langlands.Representation.MatrixCoefficient.CompactTranslateLatticeBoundProof

/-! # Rapid decay of covered square-integrable coefficients -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands MeasureTheory HarishChandraSchwartz
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

section Rate

variable {J : Type} [DecidableEq J] (w : Multiplicative (J → ℕ) →* ℂˣ) (a : J → ℝ)

/-- The coefficient decay rate in each lattice direction after multiplication by the
inverse half modulus. -/
def normalizedCartanRate (j : J) : ℝ := a j * ‖(w (.ofAdd (Pi.single j 1)) : ℂ)‖

theorem exists_geometric_cartan_bound [Fintype J]
    (ha : ∀ j, 0 < a j ∧ a j ^ 2 * ‖(w (.ofAdd (Pi.single j 1)) : ℂ)‖ ^ 2 < 1) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ d : J → ℕ,
      ∏ j, a j ^ d j ≤ ‖(w (.ofAdd d) : ℂ)‖⁻¹ * q ^ (∑ j, d j) := by
  have hw (d : J → ℕ) : 0 < ‖(w (.ofAdd d) : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero _)
  have hs (j : J) : normalizedCartanRate w a j < 1 := by
    have h := (ha j).2
    rw [← mul_pow] at h
    unfold normalizedCartanRate
    nlinarith
  obtain ⟨q, hq, hq', hle⟩ := exists_lt_one_forall_le _ hs
  refine ⟨q, hq, hq', fun d => ?_⟩
  have he : ∑ j, d j • (Pi.single j 1 : J → ℕ) = d := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [inv_mul_eq_div, le_div_iff₀ (hw d)]
  conv_lhs => rhs; rw [← he, ofAdd_sum, map_prod, Units.coe_prod, norm_prod]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg (pow_nonneg (ha j).1.le _) (norm_nonneg _))
    fun j _ => ?_
  rw [ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val, norm_pow, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (ha j).1.le (hw _).le) (hle j) _

end Rate

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "Ē" => σ.Extension
local notation "B" => GeneralLinear (m + 1) F
local notation "I" => Fin (m + 1 - 1)
local notation "Q" => Ē ⧸ Subgroup.center Ē
local notation "P" => projection σ
local notation "Ξ₀" => minorSphericalWeight F (m + 1)
local notation "H" => matrixHeight F (m + 1)
local notation "δ" => determinantNorm F (m + 1)

private theorem minor_compact_translates :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ (K : OpenSubgroup Ē) (S : Set Ē), IsCompact (K : Set Ē) → S.Finite →
      ∃ M : ℝ, ∀ w k₁ k₂ t : Ē, k₁ ∈ K → k₂ ∈ K → t ∈ S →
        Ξ₀ (P w) ≤ M * Ξ₀ (P (k₁ * w * t * k₂)) := by
  let := D.topology
  let := D.isTopologicalGroup
  intro K S hK hS
  let U := (integralGL F (m + 1)).comap (P)
  have ho : IsOpen (U : Set Ē) := by
    change IsOpen ((P) ⁻¹' (integralGL F (m + 1) : Set B))
    apply IsOpen.preimage D.continuous_projection
    have he : integralGL F (m + 1) = GeneralLinear.rankPrincipalLevel F (m + 1) 0 := by
      rw [GeneralLinear.rankPrincipalLevel_succ, Langlands.Conductor.principalLevelSubgroup_zero,
        integralGL, GeneralLinear.Iwasawa.integralRange_succ]
    rw [he]
    exact GeneralLinear.isOpen_rankPrincipalLevel F (m + 1) 0
  have hbi : ∀ k₁ ∈ U, ∀ k₂ ∈ U, ∀ g : Ē, Ξ₀ (P (k₁ * g * k₂)) = Ξ₀ (P g) := by
    intro k₁ h₁ k₂ h₂ g
    rw [map_mul, map_mul]
    exact minorSphericalWeight_integral_mul_mul h₁ h₂ _
  have htr : UniformTranslationBound (Ξ₀ ∘ P) := by
    intro x y
    obtain ⟨c, hc⟩ := exists_minorSphericalWeight_mul_le (P x) (P y)
    exact ⟨c, fun g => by simpa only [Function.comp_apply, map_mul] using hc (P g)⟩
  exact exists_le_mul_of_compact_translates (K0 := K.toSubgroup) (Ξ := Ξ₀ ∘ P) ho hK
    (fun _ => (minorSphericalWeight_pos _).le) hbi htr hS

include hn in
/-- Square-integrable coefficients on the finite cover decrease rapidly on the
preimage of the determinant norm kernel for the linear minor weight and height. -/
theorem hasRapidlyDecreasingCoefficientsOn_kp :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [μ.IsHaarMeasure] (π : SmoothRep.{0, 0, 0} ℂ Ē),
      IsSquareIntegrableModCenter π.representation μ →
      HasRapidlyDecreasingCoefficientsOn (Ξ₀ ∘ P) (H ∘ P) ((δ).ker.comap (P)) π.representation := by
  let := D.topology
  let := D.isTopologicalGroup
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  intro μ _ π hπ v ℓ
  have hr := Nat.succ_pos m
  have hbase := kpPositiveCartan_coefficient_bound σ D hn
    (one_lt_kpCartanNormalizer_sq σ D hn) μ π hπ
  obtain ⟨χ, _⟩ := hπ.2
  obtain ⟨K, S, hK, hS, hcover⟩ := exists_kpCartanLattice_cover σ D hr hn
  let τ := kpPositiveCartan σ
  let w := kpCartanNormalizer σ D hn
  obtain ⟨a, ha, C, hC, hcoeff⟩ := compactTranslateLatticeBound.{0, 0, 0}
    Ē π π.representation π.isSmooth I (fun d => τ (.ofAdd d))
      (fun i => ‖(w (.ofAdd (Pi.single i 1)) : ℂ)‖ ^ 2)
      hbase K K S hK hK hS ℓ v
  obtain ⟨q, hq, hq', hrate⟩ := exists_geometric_cartan_bound w a ha
  obtain ⟨M, hM⟩ := minor_compact_translates σ D K S hK hS
  obtain ⟨c, hc⟩ := exists_matrixHeight_cartan_bound hr ((P).comp τ)
    (hK.image D.continuous_projection) (hS.image (P))
  apply isRapidlyDecreasingOn_of_geometric (C := C * M) (c := c)
    (fun _ => (minorSphericalWeight_pos _).le) (fun _ => matrixHeight_nonneg _) hq hq'
  intro g hg
  obtain ⟨d, k₁, h₁, t, ht, k₂, h₂, z, hz, he⟩ := hcover g
  change g = k₁ * τ (.ofAdd d) * t * k₂ * z at he
  have hz' := σ.right_mem_center hz
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz'
  obtain ⟨b, hb⟩ := hz'
  have hzb : P z = GeneralLinear.scalar b := hb.symm
  refine ⟨∑ i, d i, ?_, ?_⟩
  · have hm := hM (τ (.ofAdd d) * z) k₁ k₂ t h₁ h₂ ht
    have he' : k₁ * (τ (.ofAdd d) * z) * t * k₂ = g := by
      rw [he, mul_assoc (k₁ * τ (.ofAdd d) * t), Subgroup.mem_center_iff.mp hz k₂,
        ← mul_assoc, mul_assoc (k₁ * τ (.ofAdd d)), ← Subgroup.mem_center_iff.mp hz t]
      simp only [mul_assoc]
    rw [he', map_mul, hzb] at hm
    have hu := (kpCartanNormalizer_inv_le_minorSphericalWeight σ D hn d b).trans hm
    have hbound := (hrate d).trans (mul_le_mul_of_nonneg_right hu (pow_nonneg hq.le _))
    have heq : ‖ℓ.val (π.representation g v)‖ =
        ‖ℓ.val (π.representation (k₁ * τ (.ofAdd d) * t * k₂) v)‖ := by
      rw [he]
      exact χ.norm_matrixCoefficient_mul_center ℓ.val v _ ⟨z, hz⟩
    rw [heq]
    exact (hcoeff d k₁ h₁ t ht k₂ h₂).trans
      ((mul_le_mul_of_nonneg_left hbound hC.le).trans_eq (by simp only [mul_assoc]))
  · change δ (P g) = 1 at hg
    have hpg : P g = P k₁ * P (τ (.ofAdd d)) * P t * P k₂ * GeneralLinear.scalar b := by
      rw [he, map_mul, map_mul, map_mul, map_mul, hzb]
    rw [hpg] at hg ⊢
    exact hc d _ _ _ b (Set.mem_image_of_mem _ h₁) (Set.mem_image_of_mem _ h₂)
      (Set.mem_image_of_mem _ ht) hg

/-- The orbital integrals of genuine square-integrable coefficients are continuous
at elliptic regular points, with locally bounded integrals of the absolute value. -/
theorem hasBoundedContinuousOrbitalAverage_of_kpSquareIntegrable [CharZero F] {r : ℕ}
    (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (L : LocalSplitData (projection G)) (hr : 0 < r) (hn' : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    letI := L.topology
    letI := L.isTopologicalGroup
    letI : MeasurableSpace (G.Extension ⧸ Subgroup.center G.Extension) := borel _
    letI : BorelSpace (G.Extension ⧸ Subgroup.center G.Extension) := ⟨rfl⟩
    ∀ (μ : Measure (G.Extension ⧸ Subgroup.center G.Extension)) [μ.IsHaarMeasure]
      (π : SmoothRep.{0, 0, 0} ℂ G.Extension),
      (∀ a x, π.representation (NormalizedTwoCocycle.Extension.inl G a) x = (ε.val a : ℂ) • x) →
      IsSquareIntegrableModCenter π.representation μ →
      ∀ (v : π) (ℓ : SmoothDual π.representation) (γ : G.Extension),
        IsRegularElliptic (projection G γ) →
        HasBoundedContinuousOrbitalAverage μ (fun x => ℓ.val (π.representation x v)) γ := by
  cases r with
  | zero => omega
  | succ k =>
    let := L.topology
    let := L.isTopologicalGroup
    let : MeasurableSpace (G.Extension ⧸ Subgroup.center G.Extension) := borel _
    let : BorelSpace (G.Extension ⧸ Subgroup.center G.Extension) := ⟨rfl⟩
    intro μ _ π hgen hπ
    exact hasBoundedContinuousOrbitalAverage_of_kpCoefficient G L π.representation ε hn'
      hgen hr hA μ hπ.1 (hasRapidlyDecreasingCoefficientsOn_kp G L hn' μ π hπ)

end Langlands.KazhdanPatterson
