import Langlands.Analysis.HolomorphicLinearContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentCompactIntegralShiftProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentCompactPresentationShift
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.EntireDensity
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation

/-! # Dependence on the adjacent difference in the compact picture -/

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false in
/-- The compact normalized adjacent presentation agrees at equal differences
after multiplication by the two denominators. -/
theorem adjacentCompactPresentationShift : AdjacentCompactPresentationShiftStatement := by
  intro F _ _ N B l hl
  dsimp only
  intro S a π P hP s t hst f
  let i : Fin B.length := ⟨l, by omega⟩
  let j : Fin B.length := ⟨l + 1, hl⟩
  let σ := B.adjacentSwap l hl
  let Δ (v : Fin B.length → ℂ) := v i - v j
  let shift (v : Fin B.length → ℂ) := v + (t - s)
  have hji : j ≠ i := by
    intro h
    have := congrArg Fin.val h
    change l + 1 = l at this
    omega
  have hinv : permutationInversions B.length σ = {(i, j)} :=
    permutationInversions_adjacentSwap (show i.val + 1 = j.val from rfl)
  have hshift (v : Fin B.length → ℂ) : Δ v = Δ (shift v) := by
    change v i - v j = (v i + (t i - s i)) - (v j + (t j - s j))
    change s i - s j = t i - t j at hst
    linear_combination hst
  have hshift_s : shift s = t := by simp [shift, add_comm s]
  obtain ⟨ds, U, _, hU, hn⟩ := hP
  obtain ⟨c, hU⟩ := hU
  let η := normalizingNumerator S σ ds
  let ξ := normalizingDenominator S σ ds a
  have hη (v w : Fin B.length → ℂ) (h : Δ v = Δ w) : η v = η w := by
    simp only [η, normalizingNumerator, hinv, Finset.prod_singleton, add_sub_assoc]
    exact congrArg (fun z => (S.pairL (ds i) ((ds j).map S.dual)).denominator (1 + z)) h
  have hξ (v w : Fin B.length → ℂ) (h : Δ v = Δ w) : ξ v = ξ w := by
    simp only [ξ, normalizingDenominator, hinv, Finset.prod_singleton]
    exact congrArg (fun z => (S.pairL (ds i) ((ds j).map S.dual)).denominator z *
      (S.pairEpsilon (ds i) ((ds j).map S.dual) a z : ℂ)) h
  let sectionAt (z : ℂ) (k : Fin B.length) := if k = i then z else 0
  have hsec (z : ℂ) : Δ (sectionAt z) = z := by simp [Δ, sectionAt, hji]
  have hηne : ∃ v, η v ≠ 0 := by
    obtain ⟨z, hz⟩ := (S.pairL (ds i) ((ds j).map S.dual)).nonzero
    refine ⟨sectionAt (z - 1), ?_⟩
    rw [show η (sectionAt (z - 1)) =
      (S.pairL (ds i) ((ds j).map S.dual)).denominator (1 + Δ (sectionAt (z - 1))) by
        simp only [η, normalizingNumerator, hinv, Finset.prod_singleton, add_sub_assoc]
        rfl, hsec, add_comm 1, sub_add_cancel]
    exact hz
  let C : Set (Fin B.length → ℂ) := {v | c < (Δ v).re}
  have hC : IsOpen C := isOpen_lt continuous_const
    (Complex.continuous_re.comp ((continuous_apply i).sub (continuous_apply j)))
  have hCne : C.Nonempty := by
    refine ⟨sectionAt (↑(c + 1) : ℂ), ?_⟩
    change c < (Δ (sectionAt (↑(c + 1) : ℂ))).re
    rw [hsec, Complex.ofReal_re]
    linarith
  have hηd : Differentiable ℂ η := normalizingNumerator_differentiable σ ds
  let V := C ∩ {v | η v ≠ 0}
  have hV : IsOpen V := hC.inter (isOpen_ne_fun hηd.continuous continuous_const)
  have hVne : V.Nonempty := by
    obtain ⟨v, hηv, hv⟩ := (dense_ne_zero_of_differentiable hηd hηne).exists_mem_open hC hCne
    exact ⟨v, hv, hηv⟩
  funext k m
  let φ := compactRestriction f
  let p (v : Fin B.length → ℂ) := P.chartNumerator v φ k m
  let u (v : Fin B.length → ℂ) := U.chartNumerator v φ k m
  have hnorm (v : Fin B.length → ℂ) (hηv : η v ≠ 0) (hUv : U.den v ≠ 0) :
      p v = P.den v * ((η v)⁻¹ * ξ v * ((U.den v)⁻¹ * u v)) := by
    let fv := changeExponents B π 0 v f
    have hφ : compactRestriction fv = φ := compactRestriction_changeExponents B π 0 v f
    have h := congrArg (fun A : InducedMap π v (permutedBlocks σ π)
        (permutedParameter σ v) => compactRestriction (A.val fv) k m) (hn v)
    have hPchart : compactRestriction ((P.num v).val fv) = P.chartNumerator v φ :=
      (P.chart v fv).trans (congrArg (P.chartNumerator v) hφ)
    have hUchart : compactRestriction ((U.num v).val fv) = U.chartNumerator v φ :=
      (U.chart v fv).trans (congrArg (U.chartNumerator v) hφ)
    change compactRestriction ((η v * U.den v) • (P.num v).val fv) k m =
      compactRestriction ((P.den v * ξ v) • (U.num v).val fv) k m at h
    rw [map_smul, map_smul, hPchart, hUchart] at h
    change (η v * U.den v) * p v = (P.den v * ξ v) * u v at h
    calc
      p v = ((P.den v * ξ v) * u v) / (η v * U.den v) :=
        (eq_div_iff (mul_ne_zero hηv hUv)).2 (by simpa only [mul_comm (p v)] using h)
      _ = _ := by simp only [div_eq_mul_inv, mul_inv]; ring
  let lhs (v : Fin B.length → ℂ) := P.den (shift v) * p v
  let rhs (v : Fin B.length → ℂ) := P.den v * p (shift v)
  have hshiftd : Differentiable ℂ shift := differentiable_id.add_const _
  have hpd : Differentiable ℂ p := P.chartNumerator_differentiable φ k m
  have heq : lhs = rhs := by
    apply Langlands.Analysis.eq_of_differentiable_eqOn_open
      ((P.den_differentiable.comp hshiftd).mul hpd)
      (P.den_differentiable.mul (hpd.comp hshiftd)) hV hVne
    intro v hv
    obtain ⟨hUv, hIv⟩ := hU v (by
      rw [hinv]
      intro ij hij
      obtain rfl := Finset.mem_singleton.mp hij
      exact hv.1)
    obtain ⟨hUw, hIw⟩ := hU (shift v) (by
      rw [hinv]
      intro ij hij
      obtain rfl := Finset.mem_singleton.mp hij
      change c < (Δ (shift v)).re
      rw [← hshift v]
      exact hv.1)
    have hηv : η v ≠ 0 := hv.2
    have hηw : η (shift v) ≠ 0 := hη v (shift v) (hshift v) ▸ hηv
    let fv := changeExponents B π 0 v f
    have h := adjacentCompactIntegralShift B l hl (S.selfDualMeasure a) π v (shift v)
      (hshift v) (U.value v) (U.value (shift v)) hIv hIw fv
    have hchart := congrArg (fun g : inducedKFinite (permutedBlocks σ π)
        (permutedParameter σ (shift v)) => compactRestriction g) h
    change compactRestriction ((U.value (shift v)).val (changeExponents B π v (shift v) fv)) =
      compactRestriction (changeExponents (permutedShape B σ) (permutedBlocks σ π)
        (permutedParameter σ v) (permutedParameter σ (shift v)) ((U.value v).val fv)) at hchart
    rw [compactRestriction_changeExponents _ _ _ _ ((U.value v).val fv)] at hchart
    have hφ : compactRestriction fv = φ := compactRestriction_changeExponents B π 0 v f
    have hφw : compactRestriction (changeExponents B π v (shift v) fv) = φ :=
      (compactRestriction_changeExponents B π v (shift v) fv).trans hφ
    have hUchart (w : Fin B.length → ℂ) (fw : inducedKFinite π w)
        (hw : compactRestriction fw = φ) :
        compactRestriction ((U.value w).val fw) = (U.den w)⁻¹ • U.chartNumerator w φ :=
      (U.compactRestriction_value w fw).trans
        (congrArg (fun ψ => (U.den w)⁻¹ • U.chartNumerator w ψ) hw)
    have hval : (U.den (shift v))⁻¹ * u (shift v) = (U.den v)⁻¹ * u v := by
      have he := (hUchart (shift v) _ hφw).symm.trans (hchart.trans (hUchart v fv hφ))
      exact congrFun (congrFun he k) m
    change P.den (shift v) * p v = P.den v * p (shift v)
    rw [hnorm v hηv hUv, hnorm (shift v) hηw hUw, hval,
      ← hη v (shift v) (hshift v), ← hξ v (shift v) (hshift v)]
    ring
  change P.den t * p s = P.den s * p t
  simpa only [lhs, rhs, hshift_s] using congrFun heq s

end Langlands.NormalizedIntertwining.Archimedean
