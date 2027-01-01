import Langlands.Representation.Aubert.General.OppositeCellUnit
import Langlands.Representation.Aubert.General.SecondAdjointnessCell

/-! # The prescribed open-cell unit of second adjointness -/

noncomputable section
open CategoryTheory MeasureTheory
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
universe u v

namespace Langlands.Aubert.General

/-- With integral induction duality and stable-lift Jacquet duality, the open-cell map
normalized by radical Haar volume is an adjunction unit. After bidual evaluation it
differs from the unit of the Frobenius chain by a single invertible scalar. -/
def CellSecondAdjunctionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {P M N U : Subgroup G}
    (h : IsSemidirectDecomposition P M N) (hN : IsClosed (N : Set G))
    (hδ : IsUnimodularModulus N hN) (hU : IsClosed (U : Set G))
    (hMU : M ≤ Subgroup.normalizer (U : Set G))
    (hproj : Continuous h.projection) (hPU : ∀ x : G, x ∈ P → x ∈ U → x = 1)
    (hcof : ∀ W : OpenSubgroup G, ∃ K : OpenSubgroup G,
      IsCompact (K : Set G) ∧ IsOppositeCellLevel P U K ∧ K ≤ W)
    (hmod : ∀ m : M,
      ((HaarModulus.closedInverseHalfCharacter U hU M hMU m : ℂˣ) : ℂ) *
      ((HaarModulus.closedHalfCharacter N hN P h.le_normalizer
        ⟨m, h.levi_le m.property⟩ : ℂˣ) : ℂ) *
      ((Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter U hU M hMU) m :
        ℂˣ) : ℂ) = 1)
    (_hR : SmoothRep.PreservesShortExact (normalizedJacquetFunctor.{u,max u v} U M hU hMU))
    (S : Subgroup G) [MeasurableSpace S] (meas : Measure S)
    (C : (normalizedInductionFunctor.{u,max u v} h hN).op ⋙ SmoothRep.contragredientFunctor ≅
      SmoothRep.contragredientFunctor ⋙ normalizedInductionFunctor.{u,max u v} h hN)
    (_hC : IsNaturalIntegralDuality.{u,max u v} h hN S meas C)
    (g : G) (_hB : Jacquet.HasOppositeIwahoriContractionBasis U M N g)
    (Ψ : SmoothRep.contragredientFunctor.{0,u,max u v} ⋙
        normalizedJacquetFunctor.{u,max u v} U M hU hMU ≅
      (jacquetFunctor.{u,max u v} h hN).op ⋙ SmoothRep.contragredientFunctor)
    (_hΨ : IsStableLiftDuality.{u,max u v} U M N hU hN hMU h.levi_le_normalizer g Ψ),
    letI : MeasurableSpace U := borel _
    letI : BorelSpace U := ⟨rfl⟩
    ∀ (vol : Measure U) [vol.IsHaarMeasure] [vol.Regular],
    let I := normalizedInductionFunctor.{u,max u v} h hN
    let R := normalizedJacquetFunctor.{u,max u v} U M hU hMU
    let η := oppositeCellUnit.{u,v} h hN hU hMU vol hproj hPU hcof hmod
    let F : I ⋙ SmoothRep.contragredientFunctor.{0,u,max u v}.rightOp ⊣
        SmoothRep.contragredientFunctor.{0,u,max u v} ⋙ R :=
      SmoothRep.frobeniusChainAdjunction (L := I) (R := R)
        (firstAdjointnessAdjunction.{u,v} h hN hδ) C Ψ
    ∃ a : I ⊣ R, a.unit = η ∧ ∃ c : ℂˣ, ∀ A : SmoothRep.{0,u,max u v} ℂ M,
      let uA := F.unit.app A
      a.unit.app A ≫ R.map (SmoothRep.bidualHom.{0,u,max u v} (I.obj A)) = (c : ℂ) • uA

end Langlands.Aubert.General
