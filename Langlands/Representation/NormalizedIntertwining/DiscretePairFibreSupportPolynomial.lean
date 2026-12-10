import Langlands.Representation.Filtration.CentralPolynomialGradedMap
import Langlands.Representation.Geometric.ParabolicSupportGradedProof
import Langlands.Representation.Geometric.TwoBlockGeometricSegmentScalar
import Langlands.Representation.NormalizedIntertwining.DiscretePairGeometricScalarRatio
import Langlands.Representation.Plancherel.JacquetSupportPolynomial

/-! # A support-lowering polynomial in each two-block Jacquet fibre -/

noncomputable section

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining

open CategoryTheory Classification GeneralLinear Geometric PadicField.TopologicalData
open Plancherel Polynomial
open scoped BigOperators

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- Polynomial in the first target uniformizer action, with one factor for
each possible positive terminal cut. -/
def segmentPairFibreSupportPolynomial (Δ Δ' : Segment.{uV, uF} T)
    (s s' : ℂ) : ℂ[X] :=
  ∏ i : Fin (min Δ.length Δ'.length), (X - C
    (segmentOpenUniformizerScalar Δ' s' *
      segmentPairCutUniformizerRatio Δ Δ' (i.val + 1) (s - s')))

/-- For an orbit ordering starting with the reversed open orbit, the
support polynomial takes every Jacquet class into the first support step. -/
def DiscretePairFibreSupportPolynomialStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
    (n : ℕ), 0 < n → ∀ (B : BlockShape n) (hB : B.length = 2) (m : ℕ),
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (e : Fin (m + 1) ≃ MinimalRepresentatives B B.reverse)
      (t : OrderedDoubleCosets (B.parabolic F.Carrier) (B.reverse.parabolic F.Carrier) (m + 1)),
      (∀ i, t.representative i = permutation n F.Carrier (e i).val) →
      e 0 = inverseReversalMinimal B →
      ∀ (π : Blocks.{uF, max uF uV} T B)
        (Δ : Fin B.length → Segment.{max uF uV, uF} T)
        (hΔ : ∀ i, (Δ i).degree = B.size i),
        (∀ i, T.IsSegmentQuotient (Δ i) ((hΔ i).symm ▸ π i)) →
        (Δ (Fin.cast hB.symm (1 : Fin 2))).rank = (Δ (Fin.cast hB.symm (0 : Fin 2))).rank →
        ∀ s : Fin B.length → ℂ,
          let i₀ := Fin.cast hB.symm (0 : Fin 2)
          let i₁ := Fin.cast hB.symm (1 : Fin 2)
          let A := leviTensor T B π s
          let I := (T.normalizedParabolicInductionFunctor B).obj A
          let J := (jacquetInductionFunctor T B B.reverse).obj A
          let z := B.reverse.firstBlockLeviScalar F.Carrier T.uniformizerUnit
          ∀ v : J, ∃ f : I,
            (∀ x, Induction.eval (B.parabolic F.Carrier)
              (B.inducingRepresentation (T.leviHalfCharacter B) A.representation) f x ≠ 0 →
                Induction.quotientMap (B.parabolic F.Carrier) x ∈ t.initialOrbits 1) ∧
              B.reverse.jacquetMk I.representation f =
                aeval (J.ρ z) (segmentPairFibreSupportPolynomial (Δ i₀) (Δ i₁) (s i₀) (s i₁)) v

set_option maxHeartbeats 3000000 in
theorem discretePairFibreSupportPolynomial : DiscretePairFibreSupportPolynomialStatement.{uF, uV} := by
  intro p hp F T n hn B hB m
  classical
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro e t hrep hopen π Δ hΔ hπ hrank s i₀ i₁ A I J z v
  let k := min (Δ i₀).length (Δ i₁).length
  let d := (Δ i₀).rank
  have hk : 0 < k := lt_min (Δ i₀).length_pos (Δ i₁).length_pos
  have hd : 0 < d := (Δ i₀).rank_pos
  let S := fun w : MinimalRepresentatives B B.reverse => twoBlockSourceCut w
  let hS := fun w => isIntersectionRefinement_twoBlockSourceCut F.Carrier hB w
  have hRex (w : MinimalRepresentatives B B.reverse) :
      ∃ R : BlockRefinement B.reverse, IsIntersectionRefinement (F := F.Carrier)
        B.reverse B w.val⁻¹ R :=
    (padicStandardIntersectionsTheorem.{uF} p F n hn B B.reverse w).2
  let R (w : MinimalRepresentatives B B.reverse) : BlockRefinement B.reverse := (hRex w).choose
  have hR (w : MinimalRepresentatives B B.reverse) :
      IsIntersectionRefinement (F := F.Carrier) B.reverse B w.val⁻¹ (R w) := (hRex w).choose_spec
  let filt := parabolicJacquetSupportFiltration.{uF, max uF uV} T B B.reverse t
  let piece (w : MinimalRepresentatives B B.reverse) :=
    geometricPieceFunctor.{uF, max uF uV} T B B.reverse w.val (S w) (R w) (hS w).2.1 (hR w).2.1
  have hgraded (i : Fin (m + 1)) : Nonempty (filt.graded i ≅ piece (e i)) :=
    padicParabolicSupportGradedTheorem.{uF, max uF uV}
      p F T n hn B B.reverse (m + 1) e t hrep S R hS hR i
  let gradeScalar : Fin k → ℂ := fun a => segmentOpenUniformizerScalar (Δ i₁) (s i₁) *
    segmentPairCutUniformizerRatio (Δ i₀) (Δ i₁) (a.val + 1) (s i₀ - s i₁)
  let tail (i : ℕ) (hi : i < m) : Fin (m + 1) := ⟨i + 1, by omega⟩
  let cut (i : ℕ) : ℕ := if hi : i < m then firstTargetCut (e (tail i hi)) i₀ else 0
  let valid (i : ℕ) : Prop := ∃ a : Fin k, cut i = (a.val + 1) * d
  let index (i : ℕ) : Fin k := if hi : valid i then hi.choose else ⟨0, hk⟩
  let factor (a : Fin k) : ℂ[X] := X - C (gradeScalar a)
  let P (i : ℕ) : ℂ[X] := if valid i then factor (index i) else 1
  have hcut (i : ℕ) (hi : i < m) : cut i = firstTargetCut (e (tail i hi)) i₀ := by
    simp only [cut, dite_eq_left hi]
  have hindex (i : ℕ) (hi : valid i) : cut i = ((index i).val + 1) * d := by
    simp only [index, dite_eq_left hi]
    exact hi.choose_spec
  have hP (i : ℕ) (hi : i < m) :
      aeval (((filt.atObject A).gradedRepresentation (tail i hi)).ρ z) (P i) = 0 := by
    let w := e (tail i hi)
    let G := (piece w).obj A
    obtain ⟨iso⟩ := hgraded (tail i hi)
    let E := Representation.equivOfIso (iso.app A)
    rw [RepFunctorFiltration.atObject_gradedRepresentation]
    refine CentralEigenspaceSplitting.aeval_eq_zero_of_injective_linearMap
      E.toLinearEquiv.toLinearMap E.injective _ (G.ρ z) (Rep.hom_comm_apply (iso.app A).hom z) _ ?_
    rcases twoBlockGeometricSegmentScalar.{uF, uV}
      p F T n B hB π Δ hΔ hπ s w (R w) (hR w) with hzero | ⟨j, hj, hact⟩
    · let := hzero
      exact Subsingleton.elim _ _
    · have hpos : 0 < j i₀ := by
        by_contra! h
        have hw : w = inverseReversalMinimal B := (firstTargetCut_first_eq_zero_iff hB w).mp
          (by rw [(hj i₀).2, Nat.eq_zero_of_le_zero h, zero_mul])
        have htail := congrArg Fin.val (e.injective (hw.trans hopen.symm))
        change i + 1 = 0 at htail
        omega
      obtain ⟨hle, hscalar⟩ :=
        segmentPairCutUniformizerRatio_of_twoBlockCuts hB w Δ hΔ s j hj hrank
      let a : Fin k := ⟨j i₀ - 1, by change j i₀ ≤ k at hle; omega⟩
      have ha : a.val + 1 = j i₀ := by
        change j i₀ - 1 + 1 = j i₀
        omega
      have hca : cut i = (a.val + 1) * d := by
        rw [hcut i hi, ha]
        exact (hj i₀).2
      have hv : valid i := ⟨a, hca⟩
      have he : index i = a := by
        apply Fin.ext
        have h := Nat.eq_of_mul_eq_mul_right hd ((hindex i hv).symm.trans hca)
        omega
      simp only [P, ite_eq_left hv, he, factor]
      apply LinearMap.ext
      intro x
      simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply,
        LinearMap.zero_apply, sub_eq_zero]
      rw [hact T.uniformizerUnit, hscalar]
      simp only [gradeScalar, ha, i₀, i₁]
  let used := (Finset.range m).filter valid
  have hinj : Set.InjOn index (used : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨ha', hva⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    obtain ⟨hb', hvb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    have hca := hcut a (Finset.mem_range.mp ha')
    have hcb := hcut b (Finset.mem_range.mp hb')
    have he := (hindex a hva).trans (hab ▸ (hindex b hvb).symm)
    have h := e.injective ((firstTargetCut_first_injective hB) (hca.symm.trans (he.trans hcb)))
    exact Nat.succ.inj (congrArg Fin.val h)
  have hprod : (∏ i ∈ Finset.range m, P i) = ∏ a ∈ used.image index, factor a := by
    rw [Finset.prod_image (fun _ ha _ hb hab => hinj ha hb hab), Finset.prod_filter]
  have hdvd : (∏ i ∈ Finset.range m, P i) ∣ ∏ a : Fin k, factor a := by
    rw [hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  obtain ⟨r, hr⟩ := hdvd
  have hm := aeval_tailProd_mem_first (filt.atObject A) z P hP (aeval (J.ρ z) r v)
  have hfull : aeval (J.ρ z) (∏ a : Fin k, factor a) v ∈
      (filt.atObject A).subrepresentation 1 := by
    rw [hr, aeval_mul, Module.End.mul_apply]
    exact hm
  obtain ⟨f, hf, he⟩ := (B.reverse.mem_normalizedJacquetImage _ _ _ _).mp hfull
  exact ⟨f, hf, he⟩

end Langlands.NormalizedIntertwining
