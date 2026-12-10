import Langlands.Covering.KazhdanPatterson.BlockLogHeightInvariance
import Langlands.Covering.KazhdanPatterson.KPSectionIntertwiningMajorant
import Langlands.Covering.KazhdanPatterson.KPWeylInversionMatrixContinuity
import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Representation.Geometric.StandardIntersectionsProof

/-! Convergence of the adelic spherical integral for an adjacent transposition. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight Langlands.Geometric
open _root_.MeasureTheory NumberField Set
open scoped Classical NNReal

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K

private theorem weight_eq_of_blockLogHeight_zero (B : BlockShape r) (g : AdelicGL K r)
    (hg : blockLogHeight B g = 0) {l l' : Fin r → ℝ}
    (hconst : ∀ i j, blockIndex B i = blockIndex B j → l i - l' i = l j - l' j) :
    kpEisensteinSphericalWeight l g = kpEisensteinSphericalWeight l' g := by
  let shift (b : Fin B.length) := l (B.index b ⟨0, B.positive b⟩) - l' (B.index b ⟨0, B.positive b⟩)
  have hshift (b : Fin B.length) (j : Fin (B.size b)) :
      l (B.index b j) - l' (B.index b j) = shift b :=
    hconst _ _ (by rw [blockIndex_index, blockIndex_index])
  have hsum : ∑ i, (l i - l' i) * iwasawaLog K r g i = 0 := by
    calc
      _ = ∑ p : B.Index, (l (B.index p.1 p.2) - l' (B.index p.1 p.2)) *
          iwasawaLog K r g (B.index p.1 p.2) :=
        (Fintype.sum_equiv B.indexEquiv _ _ fun _ => rfl).symm
      _ = ∑ b, shift b * blockLogHeight B g b := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hshift, blockLogHeight, Finset.mul_sum, iwasawaLog]
      _ = 0 := by simp [hg]
  simp only [kpEisensteinSphericalWeight, iwasawaWeight_eq_exp_sum]
  congr 2
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  convert hsum using 1
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem blockLogHeight_one (B : BlockShape r) :
    blockLogHeight B (1 : AdelicGL K r) = 0 := by
  have h (i : Fin r) : iwasawaNorm K r i (1 : AdelicGL K r) = 1 := by
    simpa only [Subgroup.coe_one, mul_one, map_one] using
      (iwasawaNorm_borel_mul_compact K r i 1 1)
  ext j
  simp [blockLogHeight, h]

private theorem integrable_adjacent_at_one [CompactSpace (AdeleQuotient K)]
    (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    {k k' : Fin r} (hk : k.val + 1 = k'.val) (l : Fin r → ℝ) (hl : 1 < l k - l k') :
    Integrable (borelIntertwiningIntegrand (UnipotentLiftFamily.identity K r) (simpleReflection k k')
      (kpEisensteinSphericalWeight l) 1) (Measure.pi fun _ => μ) := by
  let B := BlockShape.singletons r
  have hp : k.val + 1 < B.length := hk.symm ▸ k'.isLt
  let C := B.adjacentMerge k.val hp
  let w := simpleReflection k k'
  have hB (i : Fin r) : blockIndex B i = i := by
    simpa only [BlockShape.singletons_index (n := r) i (0 : Fin 1)] using
      (blockIndex_index (BlockShape.singletons r) i (0 : Fin 1))
  have hC (i : Fin r) : blockIndex C i = B.adjacentCollapse k.val hp i := by
    change blockIndex (B.adjacentMerge k.val hp) i = _
    rw [B.blockIndex_adjacentMerge, hB]
  have hpair : blockIndex C k = blockIndex C k' := by
    rw [hC, hC, B.adjacentCollapse_eq_iff]
    exact Or.inr (Or.inl ⟨rfl, hk.symm⟩)
  have hw (i : Fin r) : blockIndex C (w i) = blockIndex C i := by
    change blockIndex C (Equiv.swap k k' i) = blockIndex C i
    by_cases h : i = k
    · rw [h, Equiv.swap_apply_left, hpair]
    by_cases h' : i = k'
    · rw [h', Equiv.swap_apply_right, hpair]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  have hwP : GroupScheme.GeneralLinear.permGL K w ∈ C.parabolic K := by
    rw [mem_parabolic_iff_blockIndex]
    intro i j hij
    change (if i = w j then (1 : K) else 0) = 0
    refine ite_eq_right fun h => ?_
    subst i
    exact (ne_of_lt hij) (hw j).symm
  let a (i : Fin r) := -(l k - l k') * (i.val : ℝ)
  have ha : IsKPEisensteinDominant a := by
    intro i j hij
    have hj : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hij
    dsimp only [a]
    rw [hj]
    linarith
  have hshift : l k - a k = l k' - a k' := by
    have hk' : (k'.val : ℝ) = (k.val : ℝ) + 1 := by exact_mod_cast hk.symm
    dsimp only [a]
    rw [hk']
    ring
  have hconst (i j : Fin r) (hij : blockIndex C i = blockIndex C j) :
      l i - a i = l j - a j := by
    rw [hC, hC, B.adjacentCollapse_eq_iff] at hij
    rcases hij with rfl | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rfl
    · rw [show i = k from Fin.ext hi, show j = k' from Fin.ext (hj.trans hk)]
      exact hshift
    · rw [show i = k' from Fin.ext (hi.trans hk), show j = k from Fin.ext hj]
      exact hshift.symm
  refine (integrable_borelIntertwiningIntegrand_kpEisensteinSphericalWeight a ha μ hμ w 1).congr
    (ae_of_all _ fun Y => ?_)
  let u := borelMatrixUpperUnipotent (weylInversionMatrix w Y)
  let γ := (GroupScheme.GeneralLinear.permGL K w)⁻¹
  have hlog : blockLogHeight C (AdelicGL.rational K r γ * u.val) = 0 := by
    rw [blockLogHeight_rational_mul C γ ((C.parabolic K).inv_mem hwP)]
    simpa only [mul_one, blockLogHeight_one] using
      (blockLogHeight_mul_of_unitriangular C u.val u.property.1 u.property.2 (1 : AdelicGL K r))
  simp only [borelIntertwiningIntegrand, mul_one,
    borelUnipotentLift_eq_compatible (UnipotentLiftFamily.identity K r)
      (upperUnipotent r (Adeles K)).subtype (fun _ _ => rfl)]
  exact (weight_eq_of_blockLogHeight_zero C _
    (by simpa only [γ, map_inv, u, Subgroup.subtype_apply] using hlog) hconst).symm

/-- Convergence of the adelic spherical intertwining integrand for a simple
reflection requires only the strict gap along that adjacent root. -/
def KPAdelicSphericalAdjacentConvergenceStatement : Prop :=
  ∀ (μ : Measure (Adeles K)), IsCovolumeOneAdeleHaar μ →
    ∀ {k k' : Fin r}, k.val + 1 = k'.val → ∀ (l : Fin r → ℝ), 1 < l k - l k' →
      ∀ g : AdelicGL K r, Integrable (borelIntertwiningIntegrand (UnipotentLiftFamily.identity K r)
        (simpleReflection k k') (kpEisensteinSphericalWeight l) g) (Measure.pi fun _ => μ)

set_option maxHeartbeats 800000 in
theorem integrable_borelIntertwiningIntegrand_kpEisensteinSphericalWeight_adjacent :
    KPAdelicSphericalAdjacentConvergenceStatement (K := K) (r := r) := by
  intro μ hμ k k' hk l hl g
  let : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  let w := simpleReflection k k'
  let U := UnipotentLiftFamily.identity K r
  let p (Y : permutationInversions r w⁻¹ → Adeles K) : AdelicGL K r :=
    (AdelicGL.rational K r (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
      borelUnipotentLift U (weylInversionMatrix w Y)
  have hp : Continuous p :=
    continuous_const.mul (continuous_borelUnipotentLift_weylInversionMatrix U w)
  have hcont : Continuous (borelIntertwiningIntegrand U w (kpEisensteinSphericalWeight l) g) :=
    (Complex.continuous_ofReal.comp (continuous_iwasawaWeight K r _)).comp (hp.mul continuous_const)
  obtain ⟨M, hM, hbound⟩ := exists_iwasawaWeight_mul_le_of_isCompact K r
    (fun i => l i + borelRho r i) (isCompact_singleton (x := g))
  refine ((integrable_adjacent_at_one μ hμ hk l hl).norm.const_mul M).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun Y => ?_)
  change ‖kpEisensteinSphericalWeight l (p Y * g)‖ ≤ M * ‖kpEisensteinSphericalWeight l (p Y * 1)‖
  simp only [kpEisensteinSphericalWeight, Complex.norm_real, Real.norm_eq_abs, mul_one,
    abs_of_pos (iwasawaWeight_pos K r _ _)]
  exact hbound (p Y) g (mem_singleton g)

end Langlands.KazhdanPatterson
