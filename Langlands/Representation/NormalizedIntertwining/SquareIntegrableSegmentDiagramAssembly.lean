import Langlands.Representation.NormalizedIntertwining.SquareIntegrableSegmentRange
import Langlands.Representation.NormalizedIntertwining.PermutedDataTransport
import Langlands.Representation.NormalizedIntertwining.OneBlockRefinement
import Langlands.Representation.NormalizedIntertwining.GenericSegmentDiagramInputsProof
import Langlands.Representation.Classification.SquareIntegrableGenericityProof
import Langlands.Representation.Classification.SupercuspidalInductionTransports
import Langlands.Representation.Classification.SegmentProductOrderedAssembly

/-!
# MW §I.8 (ii) for square-integrable blocks from the range equality of step 2

The diagram of `SquareIntegrableSegmentDiagramStatement`, from the normalized cocycle relation,
holomorphy on tempered blocks and the range equality of step 2
(`SquareIntegrableSegmentRangeStatement`). Each square-integrable block is its own one-block
refinement (`nonempty_iso_oneBlock`), so the Library's analysis of the segment diagram along
refinements applies; square-integrable blocks are generic
(`Classification.squareIntegrableGenericity`). The three statements are hypotheses of
`squareIntegrableSegmentDiagram_of_range`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "𝕋" => F.canonicalTopologicalData

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 16000000 in
/-- The range equality of step 2, in the typing of `HasSegmentDiagramInputs`. -/
theorem squareIntegrable_restricted_range_eq
    (hrange : SquareIntegrableSegmentRangeStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {m : ℕ} (n k : Fin m → ℕ)
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ IsUnitarizable (π i).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π i).representation)
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData (segmentBlockShape n k))
    (hJ : ∀ i, ∃ A, IsNormalizedValue F ψ ν
        (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
        Fin.revPerm (fun _ => π i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv (J i).representation))
    (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (t : Fin m → ℂ)
    (ha : ∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ →
      -1 < (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) j₁ -
        permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) j₂).re)
    (hc : ∀ i j : Fin m, i < j → -1 < (t i - t j).re)
    (A₂ : InducedMap F.canonicalTopologicalData
      (permutedShape (permutedShape (segmentShape n k) w'⁻¹) w')
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) (segmentReversal k * w')
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) (segmentReversal k * w')
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))))
    (A₃ : InducedMap F.canonicalTopologicalData (permutedShape (segmentShape n k) w'⁻¹)
      (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))
      (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))
      (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) (segmentReversal k * w')
        (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)))
      (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) (segmentReversal k * w')
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))))
    (hA₂ : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w') (segmentReversal k)
        (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedBlocks (B := segmentShape n k) w'⁻¹
            (segmentBlocks F.canonicalTopologicalData k π))))
        (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) :
      RationalFamily
        (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedBlocks (B := segmentShape n k) w'⁻¹
            (segmentBlocks F.canonicalTopologicalData k π)))
        (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹)
          (segmentReversal k * w')
          (permutedBlocks (B := segmentShape n k) w'⁻¹
            (segmentBlocks F.canonicalTopologicalData k π)))
        (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))
        (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹)
          (segmentReversal k * w')
          (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) → Prop) t A₂)
    (hA₃ : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape (segmentShape n k) w'⁻¹) (segmentReversal k * w')
        (permutedBlocks (B := segmentShape n k) w'⁻¹
          (segmentBlocks F.canonicalTopologicalData k π)))
        (fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) t A₃) :
    letI := F.canonicalTopologicalData.topology
    A₂.range = A₃.range := by
  exact range_eq_of_natural.{uF, uV} ψ ν
    (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))
    w' (segmentReversal k)
    (fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)) t
    (hrange p F ψ ν m n k π hπ J hJ w' t ha hc)
    A₂ A₃ hA₂ hA₃

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 16000000 in
/-- MW §I.8 (ii): the fourth operator `N(σw, w'π', w'λ'(s))` of the segment diagram for
square-integrable blocks has a nonzero value at `s`. It is holomorphic on the open set where
(a) and (c) hold, by `segmentDiagram_fourth_isHolomorphicAt` and the range equality of step 2,
and `A₅ = A₄ A₁` is nonzero. -/
theorem squareIntegrable_fourth_exists_value_ne_zero (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (hrange : SquareIntegrableSegmentRangeStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {m : ℕ} (n k : Fin m → ℕ) (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ IsUnitarizable (π i).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π i).representation)
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData (segmentBlockShape n k))
    (hJ : ∀ i, ∃ A, IsNormalizedValue F ψ ν
        (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
        Fin.revPerm (fun _ => π i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv (J i).representation))
    (σ : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hb : ∀ (i : Fin m) (c₁ c₂ : Fin (k i + 1)), c₁ < c₂ →
      σ (segmentPosition k ⟨i, c₁⟩) < σ (segmentPosition k ⟨i, c₂⟩))
    (s : Fin m → ℂ)
    (ha : ∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ →
      -1 < (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k s) j₁ -
        permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k s) j₂).re)
    (hc : ∀ i j : Fin m, i < j → -1 < (s i - s j).re) :
    let B := permutedShape (segmentShape n k) w'⁻¹
    let π' := permutedBlocks (B := segmentShape n k) w'⁻¹
      (segmentBlocks F.canonicalTopologicalData k π)
    let θ := fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)
    let w := segmentReversal k
    let π₂ := permutedBlocks (B := B) w' π'
    let π₅ := permutedBlocks (B := B) (σ * w * w') π'
    let lam := fun t => permutedParameter (B := B) w' (θ t)
    let σwlam := fun t => permutedParameter (B := B) (σ * w * w') (θ t)
    let H₄ : RationalFamily π₂ π₅ lam σwlam → Prop :=
      IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape B w') (σ * w) π₂) lam
    ∃ A₄, IsValueAt H₄ s A₄ ∧ A₄ ≠ 0 := by
  intro B π' θ w π₂ π₅ lam σwlam H₄
  have hirr (i : Fin m) : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible := by
    let := F.canonicalTopologicalData.topology
    exact ⟨(hπ i).1, Classification.TwoFactorCommutativity.isAdmissible_of_isIrreducible F
      F.canonicalTopologicalData _ (π i).isSmooth (hπ i).1⟩
  have hgen (i : Fin m) : letI := F.canonicalTopologicalData.topology
      Whittaker.IsGeneric ψ (n i) (π i).representation :=
    Classification.squareIntegrableGenericity.{uF, uV} F F.canonicalTopologicalData (n i) (π i)
      (hπ i).1 (hπ i).2.2 (hπ i).2.1 ψ
  have hirr' (j : Fin B.length) : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π' j).representation ∧ (π' j).IsAdmissible :=
    hirr _
  have hv₀ (i : Fin m) (l : Fin 1) : |(fun _ _ => 0 : ∀ i, Fin ((fun _ => 1 : Fin m → ℕ) i) → ℝ) i l|
      < 1 / 2 := (oneBlock_offsets i l).1
  have hL' := fun t ht =>
    segment_restricted_holomorphic_ne_zero ψ ν hcoc htemp n k (fun _ => 1) (fun i _ => n i)
      (oneBlock_sum n) w' π hirr (fun i _ => π i) (fun i _ => hπ i) (fun _ _ => 0) 1
      oneBlock_offsets (nonempty_iso_oneBlock n π) t ht
  have h₂ := fun t =>
    segment_moved_restricted_holomorphic ψ ν hcoc htemp n k (fun _ => 1) (fun i _ => n i)
      (oneBlock_sum n) w' π hirr (fun i _ => π i) (fun i _ => hπ i) (fun _ _ => 0) hv₀
      (nonempty_iso_oneBlock n π) t
  have himage := fun t ht ht' =>
    squareIntegrable_restricted_range_eq.{uF, uV} hrange ψ ν n k π hπ J hJ w' t ht ht'
  obtain ⟨D, E, d, e, hDs, hEi, hd, he, hfac⟩ :=
    segment_reversal_factorization ψ ν htemp n k (fun _ => 1) (fun i _ => n i) (oneBlock_sum n) w'
      π hirr (fun i _ => π i) (fun i _ => hπ i) (fun _ _ => 0) hv₀ (nonempty_iso_oneBlock n π) J hJ
  have h₆ := segment_final_exists_presentation ψ ν htemp n k (fun _ => 1) (fun i _ => n i)
    (oneBlock_sum n) w' π hgen (fun i _ => π i) (fun i _ => hπ i) (fun _ _ => 0) hv₀
    (nonempty_iso_oneBlock n π) σ hb
  have hQ₄ := segment_fourth_exists_presentation ψ ν hcoc htemp n k (fun _ => 1) (fun i _ => n i)
    (oneBlock_sum n) w' π hirr (fun i _ => π i) (fun i _ => hπ i) (fun _ _ => 0) hv₀
    (nonempty_iso_oneBlock n π) σ
  have h₄ := segmentDiagram_fourth_isHolomorphicAt hcoc ψ ν π' hirr' J w' w σ θ
    (fun j => segmentParameter k 0 ((w'⁻¹)⁻¹ j))
      (fun j i => if i = ((segmentPosition k).symm ((w'⁻¹)⁻¹ j)).1 then 1 else 0)
      (segmentParameter_reindex_affine k fun j => (w'⁻¹)⁻¹ j) (fun t => t) D E hDs hEi d hd hfac h₆
      hQ₄ _ (isOpen_segmentConditions n k w' 1)
    (fun t ht => ⟨(hL' t ht.1 w').1, h₂ t, (hL' t ht.1 (w * w')).1, (hL' t ht.1 (σ * w * w')).1⟩)
    (fun t ht A₂ A₃ hA₂ hA₃ h => by
      let := F.canonicalTopologicalData.topology
      have heq : A₂.range = A₃.range := himage t ht.1 ht.2 A₂ A₃ hA₂ hA₃
      have hmem : A₂ h ∈ A₃.range := heq ▸ (⟨h, rfl⟩ : A₂ h ∈ A₂.range)
      obtain ⟨f, hf⟩ := hmem
      exact ⟨f, fun g => congrArg (fun x => inducedEval x g) hf.symm⟩)
    s ⟨ha, hc⟩
  exact segmentDiagram_fourth_exists_value_ne_zero hcoc ψ ν π' hirr' w' w σ θ s (hL' s ha w').1 h₄
    (hL' s ha (σ * w * w')).1 (hL' s ha (σ * w * w')).2

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 16000000 in
/-- MW §I.8 (ii): for square-integrable blocks, the full operators and the reversal supply the
inputs `HasSegmentDiagramInputs` of the segment diagram at `s`, under conditions (a), (b)
and (c). -/
theorem hasSegmentDiagramInputs_squareIntegrable (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (hrange : SquareIntegrableSegmentRangeStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {m : ℕ} (n k : Fin m → ℕ)
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ IsUnitarizable (π i).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (π i).representation)
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData (segmentBlockShape n k))
    (hJ : ∀ i, ∃ A, IsNormalizedValue F ψ ν
        (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
        Fin.revPerm (fun _ => π i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv (J i).representation))
    (σ w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (s : Fin m → ℂ)
    (ha : ∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ →
      -1 < (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k s) j₁ -
        permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k s) j₂).re)
    (hb : ∀ (i : Fin m) (c₁ c₂ : Fin (k i + 1)), c₁ < c₂ →
      σ (segmentPosition k ⟨i, c₁⟩) < σ (segmentPosition k ⟨i, c₂⟩))
    (hc : ∀ i j : Fin m, i < j → -1 < (s i - s j).re) :
    HasSegmentDiagramInputs ψ ν (B := permutedShape (segmentShape n k) w'⁻¹)
      (C := segmentBlockShape n k)
      (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))
      J w' (segmentReversal k) σ
      (fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))
      (fun t => t) s := by
  have hirr (i : Fin m) : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible := by
    let := F.canonicalTopologicalData.topology
    exact ⟨(hπ i).1, Classification.TwoFactorCommutativity.isAdmissible_of_isIrreducible F
      F.canonicalTopologicalData _ (π i).isSmooth (hπ i).1⟩
  have hgen (i : Fin m) : letI := F.canonicalTopologicalData.topology
      Whittaker.IsGeneric ψ (n i) (π i).representation :=
    Classification.squareIntegrableGenericity.{uF, uV} F F.canonicalTopologicalData (n i) (π i)
      (hπ i).1 (hπ i).2.2 (hπ i).2.1 ψ
  have hv₀ (i : Fin m) (l : Fin 1) : |(fun _ _ => 0 : ∀ i, Fin ((fun _ => 1 : Fin m → ℕ) i) → ℝ) i l|
      < 1 / 2 := (oneBlock_offsets i l).1
  obtain ⟨D, E, d, e, hDs, hEi, hd, he, hfac⟩ :=
    segment_reversal_factorization ψ ν htemp n k (fun _ => 1) (fun i _ => n i) (oneBlock_sum n) w'
      π hirr (fun i _ => π i) (fun i _ => hπ i) (fun _ _ => 0) hv₀ (nonempty_iso_oneBlock n π) J hJ
  unfold HasSegmentDiagramInputs
  intro T π₂ π₃ π₅ lam wlam σwlam H₁ H₂ H₃ H₄ H₅ H₆
  exact ⟨(segment_restricted_holomorphic_ne_zero ψ ν hcoc htemp n k (fun _ => 1) (fun i _ => n i)
      (oneBlock_sum n) w' π hirr (fun i _ => π i) (fun i _ => hπ i) (fun _ _ => 0) 1
      oneBlock_offsets (nonempty_iso_oneBlock n π) s ha w').1,
    segment_moved_restricted_holomorphic ψ ν hcoc htemp n k (fun _ => 1) (fun i _ => n i)
      (oneBlock_sum n) w' π hirr (fun i _ => π i) (fun i _ => hπ i) (fun _ _ => 0) hv₀
      (nonempty_iso_oneBlock n π) s,
    (segment_restricted_holomorphic_ne_zero ψ ν hcoc htemp n k (fun _ => 1) (fun i _ => n i)
      (oneBlock_sum n) w' π hirr (fun i _ => π i) (fun i _ => hπ i) (fun _ _ => 0) 1
      oneBlock_offsets (nonempty_iso_oneBlock n π) s ha (segmentReversal k * w')).1,
    (segment_restricted_holomorphic_ne_zero ψ ν hcoc htemp n k (fun _ => 1) (fun i _ => n i)
      (oneBlock_sum n) w' π hirr (fun i _ => π i) (fun i _ => hπ i) (fun _ _ => 0) 1
      oneBlock_offsets (nonempty_iso_oneBlock n π) s ha (σ * segmentReversal k * w')).1,
    squareIntegrable_fourth_exists_value_ne_zero.{uF, uV} hcoc htemp hrange ψ ν n k w' π hπ J hJ
      σ hb s ha hc,
    segment_final_exists_presentation ψ ν htemp n k (fun _ => 1) (fun i _ => n i)
      (oneBlock_sum n) w' π hgen (fun i _ => π i) (fun i _ => hπ i) (fun _ _ => 0) hv₀
      (nonempty_iso_oneBlock n π) σ hb,
    fun A₂ A₃ hA₂ hA₃ => squareIntegrable_restricted_range_eq.{uF, uV} hrange ψ ν n k
      π hπ J hJ w' s ha hc A₂ A₃ hA₂ hA₃,
    D, E, d, e, hDs, hEi, hd, he, hfac⟩

set_option maxHeartbeats 4000000 in
/-- MW §I.8 (ii) for square-integrable blocks, from the normalized cocycle relation, holomorphy
on tempered blocks and the range equality of step 2. -/
theorem squareIntegrableSegmentDiagram_of_range (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (hrange : SquareIntegrableSegmentRangeStatement.{uF, uV}) :
    SquareIntegrableSegmentDiagramStatement.{uF, uV} := by
  intro p hp F ψ ν m n k π hπ J hJ σ w' s
    S SJ w π' lam' S₂ ρ lam S₃ wρ wlam H₁ H₂ H₃ H₄ H₅ H₆ ha hb hc
  have hirr (i : Fin (permutedShape S w'⁻¹).length) :
      letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π' i).representation ∧ (π' i).IsAdmissible := by
    let := F.canonicalTopologicalData.topology
    have hg := hπ ((segmentPosition k).symm (w' i)).1
    exact ⟨hg.1, Classification.TwoFactorCommutativity.isAdmissible_of_isIrreducible F
      F.canonicalTopologicalData _ (π' i).isSmooth hg.1⟩
  have hdata : HasSegmentDiagramInputs (B := permutedShape S w'⁻¹) (C := SJ)
      ψ ν π' J w' w σ lam' (fun t => t) s :=
    hasSegmentDiagramInputs_squareIntegrable.{uF, uV} hcoc htemp hrange ψ ν n k π hπ J hJ σ w' s
      ha hb hc
  revert H₆ H₅ H₄ H₃ H₂ H₁ wlam wρ S₃ lam ρ S₂
  exact @segmentDiagram_of_inputs.{uF, uV} p hp F hcoc ψ ν
    _ (permutedShape S w'⁻¹) SJ π' hirr J w' w σ (Fin m) _ lam' (fun t => t) s hdata

end Langlands.NormalizedIntertwining
