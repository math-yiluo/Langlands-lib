import Langlands.Shimura.PEL.HarrisDomainHodge
import Langlands.Shimura.Unitary.HarrisArithmeticQuotient
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Compactness.CompactlyCoherentSpace

/-! # The matrix topology of the actual Harris conjugacy domain -/

noncomputable section

open Set Topology
open scoped Matrix

namespace Langlands.Shimura

universe u

variable {n : ℕ} {I : Type u} [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G" => HarrisRealGroup n I d
local notation "σ" => harrisArchimedeanInvolution n I d
set_option quotPrecheck false in
local notation "ν" => (σ).multiplier
set_option quotPrecheck false in
local notation "ρ" => (σ).underlyingUnit
local notation "h" => harrisDomainHom n I d
local notation "K" => harrisKInfinity n I d
set_option quotPrecheck false in
local notation "J" => fun i : I => signatureMatrix n (if i = d then n - 1 else n)

private theorem continuous_harrisMatrixInvolution : Continuous (σ : M → M) := by
  apply continuous_pi
  intro i
  change Continuous (fun x : M => J i * (x i)ᴴ * J i)
  exact (continuous_const.mul
    ((continuous_apply i : Continuous fun x : M => x i).matrix_conjTranspose)).mul_const _

private theorem isClosed_realSimilitudes : IsClosed ((σ).similitudes : Set (Mˣ × ℝˣ)) := by
  have hset : ((σ).similitudes : Set (Mˣ × ℝˣ)) =
      {x | (x.1 : M) * σ (x.1 : M) = algebraMap ℝ M (x.2 : ℝ)} := by
    ext x
    exact (σ).mem_similitudes_iff x
  rw [hset]
  exact isClosed_eq
    ((Units.continuous_val.comp continuous_fst).mul
      (continuous_harrisMatrixInvolution.comp (Units.continuous_val.comp continuous_fst)))
    ((continuous_algebraMap ℝ M).comp (Units.continuous_val.comp continuous_snd))

private theorem sign_of_abs_multiplier (g : G) (hg : |(ν g : ℝ)| = 1) :
    ν g = 1 ∨ ν g = -1 := by
  by_cases hp : 0 ≤ (ν g : ℝ)
  · left
    apply Units.ext
    rwa [abs_of_nonneg hp] at hg
  · right
    apply Units.ext
    rw [abs_of_neg (lt_of_not_ge hp)] at hg
    change (ν g : ℝ) = -1
    linarith

private theorem inverse_underlyingUnit_of_abs_multiplier (g : G) (hg : |(ν g : ℝ)| = 1) :
    (↑(ρ g)⁻¹ : M) = (ν g : ℝ) • σ (ρ g : M) := by
  apply Units.inv_eq_of_mul_eq_one_right
  have hEq : (ρ g : M) * σ (ρ g : M) = algebraMap ℝ M (ν g : ℝ) :=
    ((σ).mem_similitudes_iff g.val).mp g.property
  rw [mul_smul_comm, hEq, Algebra.smul_def, ← map_mul]
  rcases sign_of_abs_multiplier g hg with hp | hm
  · simp [hp]
  · simp [hm]

private theorem harrisBaseMatrix_I (i : I) :
    (ρ ((h).hom (Units.mk0 Complex.I Complex.I_ne_zero)) : M) i =
      (-Complex.I) • J i := by
  change correctedComplexHom n (if i = d then n - 1 else n) Complex.I = _
  rw [correctedComplexHom_apply]
  ext a b
  by_cases hab : a = b
  · subst b
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, signatureMatrix, smul_eq_mul]
    split_ifs <;> simp
  · simp [Matrix.diagonal_apply_ne _ hab, signatureMatrix]

private theorem harrisDomainMatrix_gram (g : G) (hg : |(ν g : ℝ)| = 1) (i : I) :
    harrisDomainMatrix (QuotientGroup.mk g : (h).Domain) i * J i =
      (((ν g : ℝ) : ℂ) * -Complex.I) •
        ((ρ g : M) i * ((ρ g : M) i)ᴴ) := by
  rw [harrisDomainMatrix_mk, inverse_underlyingUnit_of_abs_multiplier g hg,
    Pi.mul_apply, Pi.mul_apply, harrisBaseMatrix_I i, Pi.smul_apply]
  let a := (ρ g : M) i
  change a * ((-Complex.I) • J i) *
    ((ν g : ℝ) • (J i * aᴴ * J i)) * J i = _
  have hr (U : Matrix (Fin n) (Fin n) ℂ) :
      (ν g : ℝ) • U = ((ν g : ℝ) : ℂ) • U := by
    ext
    simp [Complex.real_smul, smul_eq_mul]
  have hm : a * J i * (J i * aᴴ * J i) * J i = a * aᴴ := by
    calc
      _ = a * (J i * J i) * aᴴ * (J i * J i) := by simp only [mul_assoc]
      _ = _ := by rw [signatureMatrix_sq, mul_one, mul_one]
  rw [hr, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    smul_smul, hm]

private theorem norm_entry_sq_le_domainMatrix_diag
    (g : G) (hg : |(ν g : ℝ)| = 1) (i : I) (j k : Fin n) :
    ‖(ρ g : M) i j k‖ ^ 2 ≤
      ‖(harrisDomainMatrix (QuotientGroup.mk g : (h).Domain) i * J i) j j‖ := by
  rw [harrisDomainMatrix_gram g hg i, Matrix.smul_apply, smul_eq_mul, norm_mul,
    norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hg, one_mul]
  let a := (ρ g : M) i
  have hdiag : (a * aᴴ) j j = (∑ l, Complex.normSq (a j l) : ℝ) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj]
  change ‖a j k‖ ^ 2 ≤ ‖(a * aᴴ) j j‖
  rw [hdiag, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _), Complex.sq_norm]
  exact Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ _)

private theorem harrisDomain_mk_normalize (g : G) :
    (QuotientGroup.mk (harrisNormalizeMultiplier n I d g) : (h).Domain) = QuotientGroup.mk g := by
  change (QuotientGroup.mk ((harrisSplitCentralScalar n I d
    (harrisAbsMultiplierRoot n I d g))⁻¹ * g) : G ⧸ K) = QuotientGroup.mk g
  rw [((harrisSplitCentralScalar_commute n I d
    (harrisAbsMultiplierRoot n I d g) g).inv_left).eq]
  exact QuotientGroup.mk_mul_of_mem g ((K).inv_mem (harrisSplitCentralScalar_mem n I d _))

private theorem exists_compact_lifts {S : Set M} (hS : IsCompact S) :
    ∃ B : Set G, IsCompact B ∧
      ∀ g : G, |(ν g : ℝ)| = 1 →
        harrisDomainMatrix (QuotientGroup.mk g : (h).Domain) ∈ S → g ∈ B := by
  classical
  let f (i : I) (j : Fin n) (Q : M) := (Q i * J i) j j
  choose R hR using fun (i : I) (j : Fin n) =>
    hS.exists_bound_of_continuousOn (((continuous_apply i).mul_const (J i)).matrix_elem j j).continuousOn
  let box : Set M := Set.pi univ fun i => Set.pi univ fun j => Set.pi univ fun _k : Fin n =>
    Metric.closedBall (0 : ℂ) (√(R i j))
  have hc : IsCompact box := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  let boxInv : Set M := (σ : M → M) '' box ∪ (fun u : M => -σ u) '' box
  have hi : IsCompact boxInv := (hc.image continuous_harrisMatrixInvolution).union
    (hc.image continuous_harrisMatrixInvolution.neg)
  let C : Set ℝˣ := {1, -1}
  have hC : IsCompact C := ((Set.finite_singleton (-1 : ℝˣ)).insert 1).isCompact
  let U : Set Mˣ := Units.embedProduct M ⁻¹' (box ×ˢ (MulOpposite.op '' boxInv))
  have hU : IsCompact U := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hc.prod (hi.image MulOpposite.opHomeomorph.continuous))
  let B : Set G := Subtype.val ⁻¹' (U ×ˢ C)
  refine ⟨B, isClosed_realSimilitudes.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hU.prod hC), fun g hg hgs => ?_⟩
  have hbox : (ρ g : M) ∈ box := by
    intro i _ j _ k _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle := (norm_entry_sq_le_domainMatrix_diag g hg i j k).trans (hR i j _ hgs)
    exact Real.le_sqrt_of_sq_le hle
  have hsign := sign_of_abs_multiplier g hg
  have hinv : (↑(ρ g)⁻¹ : M) ∈ boxInv := by
    rw [inverse_underlyingUnit_of_abs_multiplier g hg]
    rcases hsign with hp | hm
    · rw [hp, Units.val_one, one_smul]
      exact Or.inl ⟨_, hbox, rfl⟩
    · rw [hm, Units.val_neg, Units.val_one, neg_smul, one_smul]
      exact Or.inr ⟨_, hbox, rfl⟩
  exact ⟨⟨hbox, ⟨_, hinv, rfl⟩⟩, hsign⟩

/-- In the actual homogeneous topology, the Harris conjugacy domain
is a closed subspace of its matrix complex structures. -/
theorem isClosedEmbedding_harrisDomainMatrix [Finite I] :
    IsClosedEmbedding (harrisDomainMatrix : (h).Domain → M) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
  have : CompactlyCoherentSpace M := inferInstance
  let q : G → (h).Domain := QuotientGroup.mk
  have hc : Continuous (harrisDomainMatrix : (h).Domain → M) := continuous_harrisDomainMatrix
  have hp : IsProperMap (harrisDomainMatrix : (h).Domain → M) := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun {S} hS => ?_⟩
    obtain ⟨B, hB, hLift⟩ := exists_compact_lifts hS
    let T := B ∩ (harrisDomainMatrix ∘ q) ⁻¹' S
    have hT : IsCompact T := hB.inter_right (hS.isClosed.preimage
      (hc.comp QuotientGroup.continuous_mk))
    have heq : q '' T = harrisDomainMatrix ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact hg.2
      · intro hx
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        let a := harrisNormalizeMultiplier n I d g
        have ha : q a = q g := harrisDomain_mk_normalize g
        have hs : harrisDomainMatrix (q a) ∈ S := ha ▸ hx
        exact ⟨a, ⟨hLift a (abs_multiplier_harrisNormalizeMultiplier n I d g) hs, hs⟩, ha⟩
    rw [← heq]
    exact hT.image QuotientGroup.continuous_mk
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap hc
    harrisDomainMatrix_injective hp.isClosedMap

end Langlands.Shimura
