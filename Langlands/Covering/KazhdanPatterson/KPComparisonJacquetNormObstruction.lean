import Langlands.Covering.KazhdanPatterson.CoverOppositeHaarModulus
import Langlands.Covering.KazhdanPatterson.CoverOppositeJacquetReversal
import Langlands.Covering.KazhdanPatterson.KPReducibilityComparisonProfiles
import Langlands.Representation.Aubert.General.OppositeJacquetEigenfunctional

/-! # The Jacquet norm obstruction for a nonintegral ratio -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

/-- The norm `b ^ (x - e)` attached to a label `x` of the comparison word, where
`e = (k(k+1)/2 + a)/(k+2)` is the mean of its labels. -/
def reducibilityComparisonCenteredNorm (k : ℕ) (a b x : ℝ) : ℝ :=
  b ^ (x - reducibilityComparisonMean k a)

private theorem inv_last_norm_lt_first_norm {k : ℕ} {a b : ℝ} (hk : 0 < k)
    (ha : (k : ℝ) < a) (ha' : a < (k : ℝ) + 1) (hb : 0 < b) (hb' : b < 1)
    {p q : Equiv.Perm (Fin (k + 2))} (hp : IsReducibilityComparisonShuffle p) :
    (reducibilityComparisonCenteredNorm k a b
      (reducibilityComparisonWord k a (p (Fin.last (k + 1)))))⁻¹ <
    reducibilityComparisonCenteredNorm k a b (reducibilityComparisonWord k a (q 0)) := by
  unfold reducibilityComparisonCenteredNorm
  let e := reducibilityComparisonMean k a
  have hd : 0 < (k : ℝ) + 2 := by positivity
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : a < 2 * e := by
    have hmean : e * ((k : ℝ) + 2) = (k : ℝ) * ((k : ℝ) + 1) / 2 + a :=
      div_mul_cancel₀ _ hd.ne'
    have hgap := mul_pos hk' (sub_pos.mpr ha')
    apply (mul_lt_mul_iff_left₀ hd).mp
    rw [mul_assoc, hmean]
    linarith
  have hmax : ∀ i, reducibilityComparisonWord k a i ≤ a := by
    intro i
    refine Fin.cases (by simp) (fun j => ?_) i
    rw [reducibilityComparisonWord_succ]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans ha.le
  rw [hp.apply_last, reducibilityComparisonWord_last, zero_sub, Real.rpow_neg hb.le, inv_inv]
  apply Real.rpow_lt_rpow_of_exponent_gt hb hb'
  change reducibilityComparisonWord k a (q 0) - e < e
  linarith [hmax (q 0)]

universe u v
attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)

/-- For `k < a < k+1`, the comparison shuffle norms at the last upper block and
its first reversed block exclude unitarity by the normalized opposite Jacquet pairing. -/
theorem kp_not_isUnitarizable_of_comparisonJacquetNorms
    {k : ℕ} {a b : ℝ} (hk : 0 < k) (ha : (k : ℝ) < a) (ha' : a < (k : ℝ) + 1)
    (hb : 0 < b) (hb' : b < 1)
    (w : σ.Extension) (hw : projection σ w = B.reverseMatrix F)
    (g : σ.Extension) (π : KPGenuineSmoothRep.{v, u} σ D.topology ε) :
    letI : TopologicalSpace σ.Extension := D.topology
    let U := kpParabolicTriple σ D hn B
    let O := kpOppositeParabolicTriple σ D hn B
    let X := ((kpNormalizedJacquet σ D hn ε B).obj π).obj
    let Y := ((kpNormalizedJacquet σ D hn ε B.reverse).obj π).obj
    (∀ m ∈ U.M, m * g = g * m) →
    Jacquet.HasOppositeIwahoriContractionBasis U.U U.M O.U g →
    π.obj.IsAdmissible → Nontrivial X →
    ∀ (z : leviPreimage B σ) {N N' : ℕ}
      (s : ObjectRepFiltration X.obj N) (t : ObjectRepFiltration Y.obj N')
      (c : Fin N → ℂ) (c' : Fin N' → ℂ),
      (∀ i x, (s.gradedRepresentation i).ρ z x = c i • x) →
      (∀ i y, (t.gradedRepresentation i).ρ (kpReverseLeviEquiv σ B w hw D z) y = c' i • y) →
      (∀ i, ∃ p : Equiv.Perm (Fin (k + 2)), IsReducibilityComparisonShuffle p ∧
        ‖c i‖ = reducibilityComparisonCenteredNorm k a b
          (reducibilityComparisonWord k a (p (Fin.last (k + 1))))) →
      (∀ i, ∃ q : Equiv.Perm (Fin (k + 2)),
        ‖c' i‖ = reducibilityComparisonCenteredNorm k a b (reducibilityComparisonWord k a (q 0))) →
      ¬ IsUnitarizable π.obj.representation := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro U O X Y hcentral hBasis hAdm hX z N N' s t c c' hs ht hlast hfirst
  let e := SmoothRep.equivOfIso (kpOppositeNormalizedJacquetReversalIso σ B w hw D hn ε π).symm
  let m' := kpReverseLeviEquiv σ B w hw D z
  have : Nontrivial ((normalizedJacquetFunctor U.U U.M U.closed_U U.normalizes).obj π.obj) := hX
  have hr (m : U.M) : U.modulus m * O.modulus m = 1 :=
    kpParabolicModulus_mul_opposite σ D hn B m
  apply not_isUnitarizable_of_oppositeJacquet_graded_norms U.U U.M O.U
    U.closed_U O.closed_U U.normalizes O.normalizes g hcentral hBasis hr π.obj hAdm z Y m'
    e.toLinearEquiv (fun y => e.toIntertwiningMap.isIntertwining _ _ z y) s t c c' hs ht
  intro i j
  obtain ⟨p, hp, hi⟩ := hlast i
  obtain ⟨q, hj⟩ := hfirst j
  rw [hi, hj]
  exact inv_last_norm_lt_first_norm hk ha ha' hb hb' (q := q) hp

end Langlands.KazhdanPatterson
