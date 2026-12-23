import Langlands.Representation.RealReductive.CayleyInducedTrace
import Langlands.Representation.RealReductive.VoganFlagChamber

/-! # Changing chambers in imaginary unitary induction -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean MeasureTheory
open scoped Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
open private hasGlobalCharacter_of_summand from
  Langlands.Representation.RealReductive.FullSliceCharacterSum
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R)
set_option maxHeartbeats 2600000

/-- A direction whose centralizer in the Lie algebra centralizes the split part. -/
def IsRegularDirection (H : P.splitPart) : Prop :=
  ∀ X ∈ R.lieAlgebra, (H : A) * X = X * H → ∀ Y ∈ P.splitPart, Y * X = X * Y

/-- Keep the Levi and change the defining regular element. -/
def withRegular (H : P.splitPart) (hH : P.IsRegularDirection H) : ParabolicPair R :=
  { P with regular := H, regular_mem := H.property, regular_spec := hH }

/-- A single chamber can impose finitely many priorities in order. -/
theorem exists_orderedRegular {n : ℕ} (L : Fin n → P.splitPart) :
    ∃ H : P.splitPart, P.IsRegularDirection H ∧
      ∀ α : Module.Dual ℝ P.splitPart, P.IsRoot α → 0 < α H →
        ∀ i, (∀ j, j < i → α (L j) = 0) → 0 ≤ α (L i) := by
  induction n with
  | zero => exact ⟨P.regularElement,P.regular_spec,fun _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨K,hK,hpos⟩ := ih (fun i => L i.succ)
    obtain ⟨H,hH,hh⟩ := (P.withRegular K hK).exists_lexRegular (L 0)
    refine ⟨H,hH,?_⟩
    intro α ha hp i hi
    rcases (hh α ha).mp hp with hx|⟨hx,hk⟩
    · by_cases he : i = 0
      · subst i; exact hx.le
      · exact (hx.ne' (hi 0 (Fin.pos_of_ne_zero he))).elim
    · cases i using Fin.cases with
      | zero => exact hx.ge
      | succ i => exact hpos α ha hk i fun j hj => hi j.succ (Fin.succ_lt_succ_iff.mpr hj)

variable (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  (H : P.splitPart) (hH : P.IsRegularDirection H)

/-- The Levi class formula is unchanged, including at points where the
induced class function is defined by zero. -/
theorem inducedCharacter_withRegular (Θ : P.zeroLevi.zeroGroup → ℂ) :
    (P.withRegular H hH).inducedCharacter Θ ν = P.inducedCharacter Θ ν := rfl

/-- Change of positive roots preserves the trace on global tests. -/
theorem character_withRegular [MeasurableSpace G] [BorelSpace G]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (μA : Measure R.splitComponent) [μA.IsHaarMeasure]
    (hR : R.IsConnectedRealPoints) (hd : P.IsBasicData σ ν) (f : GlobalTestFunction R) :
    character ((P.withRegular H hH).normalizedInduction σ ν) (splitProductMeasure μ μA) f =
      character (P.normalizedInduction σ ν) (splitProductMeasure μ μA) f := by
  have hI := connectedRealPointsInnerType _ _ R hR
  obtain ⟨Θ,hΘ⟩ := P.exists_isInducingCharacter σ ν hI hd
  let χ := P.inductionTestCharacter ν
  have hc := P.continuous_inductionTestCharacter ν
  have he := P.character_eq_inducedCharacter_integral σ ν μ μA hR hd hΘ χ hc
    (P.hasSplitCharacter_of_centralExponent ν hI P σ ν (fun _ => rfl)) f
  let Q := P.withRegular H hH
  have he' := Q.character_eq_inducedCharacter_integral σ ν μ μA hR hd (Θ := Θ) hΘ χ hc
    (P.hasSplitCharacter_of_centralExponent ν hI Q σ ν (fun _ => rfl)) f
  exact he'.2.trans he.2.symm

/-- Transfer any finite irreducible Hilbert sum for the chamber selected by
`H` to the original chamber, keeping the same summands. -/
theorem isOrthogonalSumOf_of_withRegular (hR : R.IsConnectedRealPoints)
    (hd : P.IsBasicData σ ν) (hν : ∀ X, (ν X).re = 0)
    {ι : Type i} [Fintype ι] {τ : ι → HilbertRepresentation.{v,max v w} G}
    (hs : ((P.withRegular H hH).normalizedInduction σ ν).IsOrthogonalSumOf τ) :
    (P.normalizedInduction σ ν).IsOrthogonalSumOf τ := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have hI := connectedRealPointsInnerType _ _ R hR
  let := R.locallyCompactSpace
  let := R.locallyCompactSpace_zeroGroup
  obtain ⟨e, _⟩ := ((splitComponentProduct A G R).2.2 hI).1.2
  let : LocallyCompactSpace (R.zeroGroup × R.splitComponent) :=
    e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let : LocallyCompactSpace R.splitComponent :=
    (isOpenQuotientMap_snd (X := R.zeroGroup)).locallyCompactSpace
  let μ : Measure R.zeroGroup := Measure.haar
  let μA : Measure R.splitComponent := Measure.haar
  let m := splitProductMeasure μ μA
  have hm : m.IsHaarMeasure := (splitAverageTrace.{u,v,max v w} A G R hI μ μA).1
  let Q := P.withRegular H hH
  have hu := P.isUnitary_normalizedInduction σ ν hI hd.isUnitary hν
  have hu' := Q.isUnitary_normalizedInduction σ ν hI hd.isUnitary hν
  have ht := hasGlobalCharacter_of_summand hI m hs hu'
  have hs' := hs.hasGlobalCharacterSum
    (Q.hasGlobalCharacter_normalizedInduction σ ν hI hd.isIrreducible hd.isUnitary m) ht
  obtain ⟨n,δ,hδ⟩ := P.exists_isOrthogonalSumOf_normalizedInduction σ ν hI hd.isIrreducible hd.isUnitary hν
  obtain ⟨j,hj,-,-⟩ := hs
  refine hδ.of_hasGlobalCharacterSum hu
    (P.hasGlobalCharacter_normalizedInduction σ ν hI hd.isIrreducible hd.isUnitary m)
    (hasGlobalCharacter_of_summand hI m hδ hu) ht
    (fun a => HilbertRepresentation.isUnitary_of_isometricEmbedding (j a) (hj a).2 hu')
    (fun a => (hj a).1) ?_
  exact fun f => (P.character_withRegular σ ν H hH μ μA hR hd f).symm.trans (hs' f)

/-- Fine induction sums transfer with their original cardinalities. -/
theorem hasFineInductionSum_of_withRegular (hR : R.IsConnectedRealPoints)
    (hd : P.IsBasicData σ ν) (hν : ∀ X, (ν X).re = 0) {n : ℕ}
    (hs : (P.withRegular H hH).HasFineInductionSum σ ν n) : P.HasFineInductionSum σ ν n := by
  obtain ⟨Q,δ,η,-,ht,hf⟩ := hs
  exact ⟨Q,δ,η,P.isUnitary_normalizedInduction σ ν (connectedRealPointsInnerType _ _ R hR) hd.isUnitary hν,
    P.isOrthogonalSumOf_of_withRegular σ ν H hH hR hd hν ht,hf⟩

end Langlands.RealReductive.ParabolicPair
