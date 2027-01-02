import Langlands.Endoscopy.Real.ProductRealRotationTraceIsotropic
import Langlands.Endoscopy.Classical.EvenOrthogonalGeometry
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Compactness of conjugators over the twisted elliptic locus -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix.Norms.Operator

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan
open EvenOrthogonal _root_.Topology EllipticPlanes
open Set hiding matrix

variable {m : ℕ} {d : ℝˣ}
local notation "V" => Space m ℝ
local notation "Mat" => Matrix (EvenOrthogonal.Index m) (EvenOrthogonal.Index m) ℝ
local notation "O" => full m d

private theorem continuous_pair (m : ℕ) (d : ℝˣ) :
    Continuous (fun p : Space m ℝ × Space m ℝ => pairing m d p.1 p.2) := by
  unfold pairing
  fun_prop

private theorem matrix_apply (x : O) (w : V) : (matrix x).mulVec w = x.val w := by
  rw [matrix,LinearMap.toMatrix'_mulVec]
  rfl

theorem isClosedEmbedding_realMatrix (m : ℕ) (d : ℝˣ) :
    IsClosedEmbedding (matrix (m := m) (d := d)) := by
  have hi : IsInducing (realFullGL m d) := ⟨rfl⟩
  have hm : IsInducing (matrix (m := m) (d := d)) :=
    Units.isOpenEmbedding_val.isEmbedding.isInducing.comp hi
  refine ⟨⟨hm,?_⟩,?_⟩
  · intro x y h
    apply Subtype.ext
    apply LinearEquiv.ext
    intro w
    rw [← matrix_apply,← matrix_apply,h]
  · have he : range (matrix (m := m) (d := d)) =
        ⋂ v : Space m ℝ, ⋂ w : Space m ℝ, {A : Matrix (EvenOrthogonal.Index m) (EvenOrthogonal.Index m) ℝ |
          pairing m d (A.mulVec v) (A.mulVec w) = pairing m d v w} := by
      ext A
      simp only [mem_iInter,mem_ofPred_eq]
      constructor
      · rintro ⟨g,rfl⟩ v w
        rw [matrix_apply,matrix_apply]
        exact g.property v w
      · intro h
        refine ⟨EpsilonHermitianForm.ofLinearMap (form_nondegenerate m d) (Matrix.toLin' A) h,?_⟩
        exact LinearMap.toMatrix'_toLin' A
    rw [he]
    refine isClosed_iInter fun v => isClosed_iInter fun w => isClosed_eq ?_ continuous_const
    exact (continuous_pair m d).comp ((continuous_id.matrix_mulVec continuous_const).prodMk
      (continuous_id.matrix_mulVec continuous_const))

private theorem zero_intertwiner {x y : O} (hx : HasNoInvariantIsotropicSubspace x) {A : Mat}
    (ha : matrix x * A = A * matrix y)
    (hz : ∀ v w : V, pairing m d (A.mulVec v) (A.mulVec w) = 0) : A = 0 := by
  let T := Matrix.toLin' A
  have ht (v : V) : x.val (T v) = T (y.val v) := by
    change x.val (A.mulVec v) = A.mulVec (y.val v)
    rw [← matrix_apply,← matrix_apply,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,ha]
  have h₀ : (form m d).IsTotallyIsotropic (LinearMap.range T) := by
    rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩
    exact hz v w
  have h : (LinearMap.range T).map x.val.toLinearMap = LinearMap.range T := by
    apply le_antisymm
    · rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨y.val v,(ht v).symm⟩
    · rintro _ ⟨v,rfl⟩
      exact ⟨_,⟨y.val.symm v,rfl⟩,(ht _).trans (congrArg T (y.val.apply_symm_apply v))⟩
  apply Matrix.toLin'.injective
  rw [map_zero]
  exact LinearMap.range_eq_bot.mp (hx _ h₀ h)

local notation "P" => (O × O) × (Mat × ℝ)

private def normalizedPairs (K Q : Set O) : Set P :=
  ((K ×ˢ Q) ×ˢ Metric.sphere 0 1) ∩
    ({p : P | matrix p.1.1 * p.2.1 = p.2.1 * matrix p.1.2} ∩
      ⋂ v : V, ⋂ w : V, {p : P | pairing m d (p.2.1.mulVec v) (p.2.1.mulVec w) =
        p.2.2 * (p.2.2 * pairing m d v w)})

variable {K Q : Set (full m d)}

private theorem isCompact_normalizedPairs (hK : IsCompact K) (hQ : IsCompact Q) :
    IsCompact (normalizedPairs K Q) := by
  have hc := (isClosedEmbedding_realMatrix m d).continuous
  refine ((hK.prod hQ).prod (isCompact_sphere _ _)).inter_right (IsClosed.inter ?_ ?_)
  · exact isClosed_eq ((hc.comp continuous_fst.fst).mul continuous_snd.fst)
      (continuous_snd.fst.mul (hc.comp continuous_fst.snd))
  · refine isClosed_iInter fun v => isClosed_iInter fun w => isClosed_eq ?_ (by fun_prop)
    exact (continuous_pair m d).comp ((continuous_snd.fst.matrix_mulVec continuous_const).prodMk
      (continuous_snd.fst.matrix_mulVec continuous_const))

private theorem scale_ne_zero (he : ∀ x ∈ K, HasNoInvariantIsotropicSubspace x)
    {p : P} (hp : p ∈ normalizedPairs K Q) : p.2.2 ≠ 0 := by
  intro h
  have hA : p.2.1 = 0 := by
    apply zero_intertwiner (he _ hp.1.1.1) hp.2.1
    intro v w
    have hv := mem_iInter.mp (mem_iInter.mp hp.2.2 v) w
    simp only [mem_ofPred_eq,h,zero_mul] at hv
    exact hv
  have hs := hp.1.2
  rw [show p.2 = 0 from Prod.ext hA h,Metric.mem_sphere,dist_self] at hs
  exact zero_ne_one hs

private theorem matrix_mul (x y : O) : matrix (x * y) = matrix x * matrix y :=
  congrArg Units.val (map_mul (realFullGL m d) x y)

private theorem normalized_mem {x g : O} (hx : x ∈ K) (hg : g⁻¹ * x * g ∈ Q) :
    ((x,g⁻¹ * x * g), ‖(matrix g,(1 : ℝ))‖⁻¹ • (matrix g,(1 : ℝ))) ∈ normalizedPairs K Q := by
  let t := ‖(matrix g,(1 : ℝ))‖⁻¹
  refine ⟨⟨⟨hx,hg⟩,?_⟩,?_,?_⟩
  · have hn : (matrix g,(1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · change matrix x * (t • matrix g) = (t • matrix g) * matrix (g⁻¹ * x * g)
    rw [mul_smul_comm,smul_mul_assoc,← matrix_mul,← matrix_mul,← mul_assoc,← mul_assoc,
      mul_inv_cancel,one_mul]
  · refine mem_iInter.mpr fun v => mem_iInter.mpr fun w => ?_
    change form m d ((t • matrix g).mulVec v) ((t • matrix g).mulVec w) =
      (t • (1 : ℝ)) * ((t • (1 : ℝ)) * form m d v w)
    rw [Matrix.smul_mulVec,Matrix.smul_mulVec,matrix_apply,matrix_apply,
      (form m d).map_smul_left,(form m d).map_smul_right,RingInvo.conj_id_apply,
      g.property,smul_eq_mul,mul_one]
    rw [mul_comm _ t]

/-- The conjugators taking some element of `K` into `Q` lie in a common compact set. -/
theorem exists_isCompact_conjugators (hK : IsCompact K) (hQ : IsCompact Q)
    (he : ∀ x ∈ K, HasNoInvariantIsotropicSubspace x) :
    ∃ C : Set O, IsCompact C ∧ ∀ x ∈ K, ∀ g : O, g⁻¹ * x * g ∈ Q → g ∈ C := by
  let F (p : P) := p.2.2⁻¹ • p.2.1
  have hF : ContinuousOn F (normalizedPairs K Q) :=
    (continuous_snd.snd.continuousOn.inv₀ (fun _ hp => scale_ne_zero he hp)).smul
      continuous_snd.fst.continuousOn
  have hC := (isCompact_normalizedPairs hK hQ).image_of_continuousOn hF
  refine ⟨_,(isClosedEmbedding_realMatrix m d).isCompact_preimage hC,?_⟩
  intro x hx g hg
  refine ⟨_,normalized_mem hx hg,?_⟩
  have hn : (matrix g,(1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  let t := ‖(matrix g,(1 : ℝ))‖⁻¹
  change (t • (1 : ℝ))⁻¹ • (t • matrix g) = matrix g
  rw [smul_eq_mul,mul_one,inv_smul_smul₀ (inv_ne_zero (norm_ne_zero_iff.mpr hn))]

/-- The conjugation map on a family of real orthogonal transformations. -/
def orthogonalConjugation (K : Set O) (H : Subgroup O) (p : K × H) : O :=
  p.2.val⁻¹ * p.1.val * p.2.val

/-- Conjugation by any closed subgroup is proper over a compact family whose
members stabilize no nonzero totally isotropic subspace. -/
theorem isProperMap_conjugation (hK : IsCompact K)
    (he : ∀ x ∈ K, HasNoInvariantIsotropicSubspace x) (H : Subgroup O) (hH : IsClosed (H : Set O)) :
    IsProperMap (orthogonalConjugation K H) := by
  unfold orthogonalConjugation
  have : T2Space O := (isClosedEmbedding_realMatrix m d).isEmbedding.t2Space
  have : LocallyCompactSpace Mat := @locallyCompact_of_proper Mat _ (FiniteDimensional.proper ℝ _)
  have : LocallyCompactSpace O := (isClosedEmbedding_realMatrix m d).locallyCompactSpace
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun p : K × H => p.2.val⁻¹ * p.1.val * p.2.val) := by fun_prop
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc,fun Q hQ => ?_⟩
  obtain ⟨C,hC,hs⟩ := exists_isCompact_conjugators hK hQ he
  refine (isCompact_univ.prod (hH.isClosedEmbedding_subtypeVal.isCompact_preimage hC)).of_isClosed_subset
    (hQ.isClosed.preimage hc) ?_
  intro p hp
  exact ⟨mem_univ _,hs _ p.1.property p.2.val hp⟩

theorem isClosed_special_real (m : ℕ) (d : ℝˣ) : IsClosed (special m d : Set (full m d)) := by
  have h : (special m d : Set (full m d)) = {x | (matrix x).det = 1} := by
    ext x
    exact mem_special_iff x
  rw [h]
  exact isClosed_eq (isClosedEmbedding_realMatrix m d).continuous.matrix_det continuous_const

/-- In particular the union of the special orthogonal conjugacy classes over `K` is closed. -/
theorem isClosed_special_conjugates (hK : IsCompact K)
    (he : ∀ x ∈ K, HasNoInvariantIsotropicSubspace x) :
    IsClosed (range (orthogonalConjugation K (special m d))) :=
  (isProperMap_conjugation hK he _ (isClosed_special_real m d)).isClosedMap.isClosed_range

/-- Properness over a compact set of simple twisted rotations. The chart signs may vary. -/
theorem isProperMap_twisted_rotations (hK : IsCompact K)
    (he : ∀ x ∈ K, ∃ s : PairSigns m, x ∈ regularChartSet d s) :
    IsProperMap (orthogonalConjugation K (special m d)) := by
  apply isProperMap_conjugation hK _ _ (isClosed_special_real m d)
  intro x hx
  obtain ⟨s,hs⟩ := he x hx
  exact hasNoInvariantIsotropicSubspace_of_regularChartSet hs

theorem isCompact_specialCentralizer {x : O} {s : PairSigns m} (hx : x ∈ regularChartSet d s) :
    IsCompact {g : special m d | Commute x g.val} := by
  have hp := isProperMap_twisted_rotations (K := {x}) isCompact_singleton
    (fun y hy => ⟨s,(mem_singleton_iff.mp hy).symm ▸ hx⟩)
  have h := (hp.isCompact_preimage (isCompact_singleton (x := x))).image continuous_snd
  convert h using 1
  ext g
  constructor
  · intro hg
    refine ⟨(⟨x,rfl⟩,g),?_,rfl⟩
    change g.val⁻¹ * x * g.val = x
    rw [mul_assoc,hg.eq,inv_mul_cancel_left]
  · rintro ⟨⟨⟨y,hy⟩,g⟩,h,rfl⟩
    obtain rfl := mem_singleton_iff.mp hy
    change g.val⁻¹ * y * g.val = y at h
    rw [mul_assoc,inv_mul_eq_iff_eq_mul] at h
    exact h

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
