import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardAdjacentInjectivity
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairNormalizedValue

/-! Boundary injectivity for adjacent exchanges of real standard discrete blocks. -/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear BlockShape Langlands.Archimedean Langlands.LocalFactor.Archimedean

set_option backward.isDefEq.respectTransparency false

private theorem standard_block_parameter (y : RealBlock) (hy : IsRealUnitaryDiscreteBlock y) :
    IsRealLanglandsParameter (realStandardBlock y.rank [y]) [y] := by
  apply isRealLanglandsParameter_realStandardBlock_singleton
  intro d hd
  subst y
  exact hy.2

private theorem standard_block_tempered (y : RealBlock) (hy : IsRealUnitaryDiscreteBlock y) :
    IsTemperedBlock realParameterSystem (realStandardBlock y.rank [y]) := by
  refine ⟨[y], standard_block_parameter y hy, ?_⟩
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  exact hy.1

private def pairHasInjectiveValue {n : ℕ} (a : ℝˣ) (C : BlockShape n) (hc : C.length = 2)
    (x : Fin 2 → RealBlock) (t : Fin 2 → ℂ) : Prop :=
  HasInjectiveNormalizedValue realParameterSystem a
    (Equiv.swap ((finCongr hc).symm 0) ((finCongr hc).symm 1))
    (realStandardSingletonBlocks C (x ∘ finCongr hc)) (t ∘ finCongr hc)

private theorem pairHasInjectiveValue_congr {n : ℕ} {a : ℝˣ} {C D : BlockShape n}
    {hc : C.length = 2} {hd : D.length = 2} {x : Fin 2 → RealBlock} {t : Fin 2 → ℂ}
    (h : C = D) : pairHasInjectiveValue a D hd x t → pairHasInjectiveValue a C hc x t := by
  subst D
  exact id

private theorem pair_hasInjectiveValue
    (hex : UnnormalizedPresentationExistenceFor ℝ) (a : ℝˣ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (y z : RealBlock) (hy : y.rank = m) (hz : z.rank = n)
    (hdy : IsRealUnitaryDiscreteBlock y) (hdz : IsRealUnitaryDiscreteBlock z)
    (t : Fin 2 → ℂ) (ht : (t 0 - t 1).re = 0) :
    pairHasInjectiveValue a (Shahidi.twoBlocks m n hm hn) rfl ![y, z] t := by
  subst m
  subst n
  cases y with
  | character c =>
    cases z with
    | character d =>
      have hEq : Shahidi.twoBlocks 1 1 hm hn = singletons 2 :=
        BlockShape.ext_of_size rfl fun l => by fin_cases l <;> rfl
      apply pairHasInjectiveValue_congr hEq (hd := rfl)
      apply realSingletonAdjacentBoundaryInjectivity a 2 _ _ 0 1 (by decide) t ht
      intro l
      fin_cases l
      · exact ⟨isIrreducibleAdmissible_realStandardBlock_singleton (.character c),
          standard_block_tempered (.character c) hdy⟩
      · exact ⟨isIrreducibleAdmissible_realStandardBlock_singleton (.character d),
          standard_block_tempered (.character d) hdz⟩
    | induced d =>
      have hEq : Shahidi.twoBlocks 1 2 hm hn = RealMixedPair.shape false :=
        BlockShape.ext_of_size rfl fun l => by fin_cases l <;> rfl
      apply pairHasInjectiveValue_congr hEq (hd := rfl)
      apply RealMixedPair.exists_injective_value hex a false c d hdz.2 t
      have hc : c.exponent.re = 0 := hdy.1
      have hd : d.exponent.re = 0 := hdz.1
      simpa [RealMixedPair.relativeExponent, Complex.add_re, Complex.sub_re, hc, hd] using ht
  | induced d =>
    cases z with
    | character c =>
      have hEq : Shahidi.twoBlocks 2 1 hm hn = RealMixedPair.shape true :=
        BlockShape.ext_of_size rfl fun l => by fin_cases l <;> rfl
      apply pairHasInjectiveValue_congr hEq (hd := rfl)
      apply RealMixedPair.exists_injective_value hex a true c d hdy.2 t
      have hc : c.exponent.re = 0 := hdz.1
      have hd : d.exponent.re = 0 := hdy.1
      simpa [RealMixedPair.relativeExponent, Complex.add_re, Complex.sub_re, hc, hd] using ht
    | induced e =>
      have hEq : Shahidi.twoBlocks 2 2 hm hn = realInducedPairShape :=
        BlockShape.ext_of_size rfl fun l => by fin_cases l <;> rfl
      apply pairHasInjectiveValue_congr hEq (hd := rfl)
      apply realInducedPairBlocks_exists_injective_value hex a d e hdy.2 hdz.2 t
      have hd : d.exponent.re = 0 := hdy.1
      have he : e.exponent.re = 0 := hdz.1
      simpa [Complex.add_re, Complex.sub_re, hd, he] using ht

/-- In a real standard-model induction of unitary discrete blocks, adjacent normalized
exchanges at equal real parts have an injective regular value. -/
def RealStandardAdjacentBoundaryInjectivity : Prop :=
  ∀ (a : ℝˣ) (N : ℕ) (B : BlockShape N) (x : Fin B.length → RealBlock),
    (∀ l, (x l).rank = B.size l) → (∀ l, IsRealUnitaryDiscreteBlock (x l)) →
    ∀ (i j : Fin B.length), i.val + 1 = j.val →
      ∀ s : Fin B.length → ℂ, (s i - s j).re = 0 →
        HasInjectiveNormalizedValue realParameterSystem a (Equiv.swap i j)
          (realStandardSingletonBlocks B x) s

/-- The two-block boundary results and the compact slice formula give injectivity for an
adjacent exchange in arbitrary real rank. -/
theorem realStandardAdjacentBoundaryInjectivity (hex : UnnormalizedPresentationExistenceFor ℝ) :
    RealStandardAdjacentBoundaryInjectivity := by
  intro a N B x hx hdisc i j hij s hs
  have hadm (l : Fin B.length) : ((realStandardSingletonBlocks B x) l).IsIrreducibleAdmissible := by
    unfold realStandardSingletonBlocks
    rw [← hx l]
    exact isIrreducibleAdmissible_realStandardBlock_singleton (x l)
  have hpars : IsBlockParameters realParameterSystem (realStandardSingletonBlocks B x)
      (fun l => [x l]) := by
    intro l
    change IsRealLanglandsParameter (realStandardBlock (B.size l) [x l]) [x l]
    rw [← hx l]
    exact standard_block_parameter (x l) (hdisc l)
  obtain ⟨A₂, hA₂, hinj⟩ := pair_hasInjectiveValue hex a (B.positive i) (B.positive j) (x i) (x j)
    (hx i) (hx j) (hdisc i) (hdisc j) (AdjacentIntegral.pairEntries i j s) hs
  exact AdjacentIntegral.exists_injective_normalizedValue_of_pair hij hex a x hx hadm hpars s
    (A₂ := A₂) hA₂ hinj

end Langlands.NormalizedIntertwining.Archimedean
