import Langlands.Representation.NormalizedIntertwining.GenericSegmentRangeEquality
import Langlands.Representation.NormalizedIntertwining.SegmentDiagramFourthHolomorphy
import Langlands.Representation.NormalizedIntertwining.SegmentDiagramReversalInputs
import Langlands.Representation.NormalizedIntertwining.GenericSegmentDiagramReduction

/-!
# The inputs of the generic segment diagram (MW §I.11)
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- At the point `t₀` with `t₀_i = -(M + 1) i`, `M = ∑ k_i`, entries of the segment parameter in
increasing positions differ by at least `1` in real part. -/
theorem segmentParameter_dominant_gap {m : ℕ} (k : Fin m → ℕ) (a b : Fin (∑ i, (k i + 1)))
    (hab : a < b) :
    1 ≤ (segmentParameter k (fun i => ((-(((∑ i, k i : ℕ) : ℝ) + 1) * (i.val : ℝ) : ℝ) : ℂ)) a - segmentParameter k (fun i => ((-(((∑ i, k i : ℕ) : ℝ) + 1) * (i.val : ℝ) : ℝ) : ℂ)) b).re := by
  have hk (i : Fin m) : (k i : ℝ) ≤ ((∑ i, k i : ℕ) : ℝ) := by
    exact_mod_cast Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (k j))
      (Finset.mem_univ i)
  have hM : (0 : ℝ) ≤ ((∑ i, k i : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨⟨i, c⟩, rfl⟩ := (segmentPosition k).surjective a
  obtain ⟨⟨j, d⟩, rfl⟩ := (segmentPosition k).surjective b
  have hlt := (BlockShape.finSigmaFinEquiv_lt_iff (L := fun i => k i + 1) ⟨i, c⟩ ⟨j, d⟩).mp hab
  simp only [segmentParameter, Equiv.symm_apply_apply, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re]
  have hc : (c.val : ℝ) ≤ k i := by exact_mod_cast Nat.le_of_lt_succ c.isLt
  have hd : (d.val : ℝ) ≤ k j := by exact_mod_cast Nat.le_of_lt_succ d.isLt
  have hc0 : (0 : ℝ) ≤ c.val := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ d.val := Nat.cast_nonneg _
  have hcx : ((((segmentPosition k).symm (segmentPosition k ⟨i, c⟩)).2 : ℕ) : ℝ) = c.val :=
    congrArg (fun x : (Σ i, Fin (k i + 1)) => ((x.2 : ℕ) : ℝ))
      ((segmentPosition k).symm_apply_apply ⟨i, c⟩)
  have hdx : ((((segmentPosition k).symm (segmentPosition k ⟨j, d⟩)).2 : ℕ) : ℝ) = d.val :=
    congrArg (fun x : (Σ i, Fin (k i + 1)) => ((x.2 : ℕ) : ℝ))
      ((segmentPosition k).symm_apply_apply ⟨j, d⟩)
  rw [hcx, hdx]
  rcases hlt with hij | ⟨hij, hcd⟩
  · change i < j at hij
    have hgap : (1 : ℝ) ≤ (j.val : ℝ) - i.val := by
      have hnat : i.val + 1 ≤ j.val := hij
      have h' : ((i.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hnat
      push_cast at h'
      linarith
    have hsep := mul_le_mul_of_nonneg_left hgap
      (show (0 : ℝ) ≤ ((∑ i, k i : ℕ) : ℝ) + 1 by linarith)
    rw [mul_one, mul_sub] at hsep
    linarith [hk i, hk j]
  · change i = j at hij
    subst hij
    have hcd' : (c.val : ℝ) + 1 ≤ d.val := by exact_mod_cast hcd
    linarith

set_option maxHeartbeats 2000000 in
/-- Under condition (a) of §I.11 at `t`, the restriction of every `N(σ, π', ·)` along `λ'` is
holomorphic at `t` with nonzero values. -/
theorem segment_restricted_holomorphic_ne_zero
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    {m : ℕ} (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
    (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (segmentShape n k).length))
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier))
    (hδ : ∀ i l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i l).representation ∧ IsUnitarizable (δ i l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation)
    (v : ∀ i, Fin (len i) → ℝ) (ε : ℝ) (hv : ∀ i l, |v i l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i l|)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced
      (literalRefinementShape n len n' hsum i) (δ i) (v i)))
    (t : Fin m → ℂ)
    (ha : ∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ →
      -ε < (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) j₁ -
        permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) j₂).re)
    (σ : Equiv.Perm (Fin (segmentShape n k).length)) :
    IsHolomorphicAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape (segmentShape n k) w'⁻¹) σ (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))) (fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) t ∧
      ∀ A, IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape (segmentShape n k) w'⁻¹) σ (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))) (fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) t A → A ≠ 0 :=
  restricted_holomorphic_ne_zero_of_normalized ψ ν (fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))
    (fun j => segmentParameter k 0 ((w'⁻¹)⁻¹ j))
    (fun j i => if i = ((segmentPosition k).symm ((w'⁻¹)⁻¹ j)).1 then 1 else 0)
    (segmentParameter_reindex_affine k fun j => (w'⁻¹)⁻¹ j)
    (segment_holomorphic_ne_zero ψ ν hcoc htemp n k len n' hsum w' π hπ δ hδ v ε hv hiso t ha σ).1
    (segment_holomorphic_ne_zero ψ ν hcoc htemp n k len n' hsum w' π hπ δ hδ v ε hv hiso t ha σ).2

set_option maxHeartbeats 4000000 in
/-- The restriction of `N(w, w'π', ·)` along `w'λ'` is holomorphic at every `t`. -/
theorem segment_moved_restricted_holomorphic
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    {m : ℕ} (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
    (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (segmentShape n k).length))
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier))
    (hδ : ∀ i l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i l).representation ∧ IsUnitarizable (δ i l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation)
    (v : ∀ i, Fin (len i) → ℝ) (hv : ∀ i l, |v i l| < 1 / 2)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced
      (literalRefinementShape n len n' hsum i) (δ i) (v i)))
    (t : Fin m → ℂ) :
    IsHolomorphicAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w') (segmentShapeReversal n k)
        (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))))
        (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) :
      RationalFamily (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))) (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) (segmentShapeReversal n k * w')
          (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))) (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) (segmentShapeReversal n k * w')
          (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) → Prop) t := by
  obtain ⟨P, hP, hreg⟩ :=
    segment_moved_holomorphic ψ ν hcoc htemp n k len n' hsum w' π hπ δ hδ v hv hiso t
  exact isHolomorphicAt_restricted_of_isRegularAt hP (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))
    (fun j => segmentParameter k 0 ((w'⁻¹)⁻¹ (w'⁻¹ j)))
    (fun j i => if i = ((segmentPosition k).symm ((w'⁻¹)⁻¹ (w'⁻¹ j))).1 then 1 else 0)
    (segmentParameter_reindex_affine k fun j => (w'⁻¹)⁻¹ (w'⁻¹ j)) hreg

set_option maxHeartbeats 4000000 in
/-- Every restriction of `N(ρ, w'π', ·)` along `w'λ'` has a presentation: at the point `t₀` of
`segmentParameter_dominant_gap`, `N(ρ, w'π', w'λ'(t₀))` is holomorphic, by the refinement into
square-integrable factors. -/
theorem segment_moved_exists_restrictedPresentation
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    {m : ℕ} (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
    (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (segmentShape n k).length))
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier))
    (hδ : ∀ i l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i l).representation ∧ IsUnitarizable (δ i l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation)
    (v : ∀ i, Fin (len i) → ℝ) (hv : ∀ i l, |v i l| < 1 / 2)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced
      (literalRefinementShape n len n' hsum i) (δ i) (v i)))
    (ρ : Equiv.Perm (Fin (segmentShape n k).length)) :
    ∃ Q, IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w') ρ (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))))
        (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) Q := by
  let T := F.canonicalTopologicalData
  let R := permutedSegmentRefinement n k len n' hsum w'
  let δ' : ∀ j, Blocks.{uF, max uF uV} T (R j) := fun j l =>
    δ ((segmentShapePosition n k).symm (w' j)).1 l
  let v' : ∀ j, Fin (R j).length → ℝ := fun j l => v ((segmentShapePosition n k).symm (w' j)).1 l
  have hs₀ : ∀ i j : Fin (segmentShape n k).length, i < j →
      -(0 : ℝ) < ((permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k (fun i => ((-(((∑ i, k i : ℕ) : ℝ) + 1) * (i.val : ℝ) : ℝ) : ℂ))))) i - (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k (fun i => ((-(((∑ i, k i : ℕ) : ℝ) + 1) * (i.val : ℝ) : ℝ) : ℂ))))) j).re := by
    intro i j hij
    have h := segmentParameter_dominant_gap k i j hij
    have e (x : Fin (segmentShape n k).length) : (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k (fun i => ((-(((∑ i, k i : ℕ) : ℝ) + 1) * (i.val : ℝ) : ℝ) : ℂ))))) x = segmentParameter k (fun i => ((-(((∑ i, k i : ℕ) : ℝ) + 1) * (i.val : ℝ) : ℝ) : ℂ)) x := by
      change segmentParameter k (fun i => ((-(((∑ i, k i : ℕ) : ℝ) + 1) * (i.val : ℝ) : ℝ) : ℂ)) ((w'⁻¹)⁻¹ (w'⁻¹ x)) = _
      rw [inv_inv]
      exact congrArg _ (w'.apply_symm_apply x)
    rw [e i, e j]
    linarith
  have hhol := (squareIntegrableRefinement_holomorphic_ne_zero refinedIntertwiningAtPoint
    hcoc htemp ψ ν (B := permutedShape (permutedShape (segmentShape n k) w'⁻¹) w') (permutedBlocks (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)))
    (fun j => hπ _) (permutedRefinement _ R w') (fun j => δ' (w'⁻¹ j)) (fun j => v' (w'⁻¹ j))
    (fun j l => hδ ((segmentShapePosition n k).symm (w' (w'⁻¹ j))).1 l)
    (fun j => hiso ((segmentShapePosition n k).symm (w' (w'⁻¹ j))).1) ρ (permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k (fun i => ((-(((∑ i, k i : ℕ) : ℝ) + 1) * (i.val : ℝ) : ℝ) : ℂ)))))
    (refinedParameter_neg_one_lt (permutedRefinement _ R w') (fun j => v' (w'⁻¹ j)) 0
      (fun j l => let i := ((segmentShapePosition n k).symm (w' (w'⁻¹ j))).1
        ⟨hv i l, by linarith [hv i l]⟩) _ hs₀)).1
  obtain ⟨P, hP, hreg⟩ := hhol
  obtain ⟨Q, hQ, _⟩ := isHolomorphicAt_restricted_of_isRegularAt hP (fun t => permutedParameter (B := permutedShape (segmentShape n k) w'⁻¹) w'
          (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))
    (fun j => segmentParameter k 0 ((w'⁻¹)⁻¹ (w'⁻¹ j)))
    (fun j i => if i = ((segmentPosition k).symm ((w'⁻¹)⁻¹ (w'⁻¹ j))).1 then 1 else 0)
    (segmentParameter_reindex_affine k fun j => (w'⁻¹)⁻¹ (w'⁻¹ j)) (s := (fun i => ((-(((∑ i, k i : ℕ) : ℝ) + 1) * (i.val : ℝ) : ℝ) : ℂ))) hreg
  exact ⟨Q, hQ⟩

/-- Conditions (a) and (c) of §I.11 define an open set of parameters `t`. -/
theorem isOpen_segmentConditions {m : ℕ} (n k : Fin m → ℕ)
    (w' : Equiv.Perm (Fin (segmentShape n k).length)) (ε : ℝ) :
    IsOpen {t : Fin m → ℂ | (∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ →
      -ε < (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) j₁ -
        permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) j₂).re) ∧
      ∀ i j : Fin m, i < j → -ε < (t i - t j).re} := by
  have hcont (j : Fin (∑ i, (k i + 1))) :
      Continuous fun t : Fin m → ℂ => segmentParameter k t j := by
    unfold segmentParameter
    exact continuous_const.add (continuous_apply _)
  rw [Set.ofPred_and]
  refine IsOpen.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun j₁ => isOpen_iInter_of_finite fun j₂ =>
      isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt continuous_const
      (Complex.continuous_re.comp ((hcont ((w'⁻¹)⁻¹ j₁)).sub (hcont ((w'⁻¹)⁻¹ j₂))))
  · simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply i).sub (continuous_apply j)))

/-- A square-integrable representation is tempered. -/
theorem isTempered_of_isSquareIntegrable {N : ℕ}
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier))
    (h : letI := F.canonicalTopologicalData.topology
      F.canonicalTopologicalData.IsSquareIntegrable δ.representation) :
    letI := F.canonicalTopologicalData.topology
    F.canonicalTopologicalData.IsTempered δ.representation := by
  let := F.canonicalTopologicalData.topology
  have := F.canonicalTopologicalData.generalLinearTopologicalGroup N
  let := F.canonicalTopologicalData.centralQuotientMeasurableSpace N
  have := F.canonicalTopologicalData.centralQuotientBorelSpace N
  intro μ _
  exact isTemperedModCenter_of_squareIntegrable μ (h μ)

/-- The presentations `π_i ≅ δ_{i,1}[v_{i,1}] × ⋯` of `GenericSegmentDiagramInputsStatement` can
be taken on the shapes `literalRefinementShape`, with block sizes written `n'_{i,l} + 1`. -/
theorem exists_literalRefinement {m : ℕ} (n : Fin m → ℕ)
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier)) (ε : ℝ)
    (href : ∀ i, letI := F.canonicalTopologicalData.topology
      ∃ (C : BlockShape (n i + 1))
        (δ : ∀ l, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (C.size l) F.Carrier))
        (v : Fin C.length → ℝ),
        (∀ l, Representation.IsIrreducible (δ l).representation ∧
          IsUnitarizable (δ l).representation ∧
          F.canonicalTopologicalData.IsSquareIntegrable (δ l).representation) ∧
        (∀ l, |v l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v l|) ∧
        Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced C δ v)) :
    ∃ (len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ) (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1)
      (δ : letI := F.canonicalTopologicalData.topology
        ∀ i (l : Fin (len i)), SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier))
      (v : ∀ i, Fin (len i) → ℝ),
      (∀ i l, letI := F.canonicalTopologicalData.topology
        Representation.IsIrreducible (δ i l).representation ∧ IsUnitarizable (δ i l).representation ∧
          F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation) ∧
      (∀ i l, |v i l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i l|) ∧
      ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced
        (literalRefinementShape n len n' hsum i) (δ i) (v i)) := by
  have h' : ∀ i, ∃ (len : ℕ) (n' : Fin len → ℕ) (hsum : ∑ l, (n' l + 1) = n i + 1)
      (δ : letI := F.canonicalTopologicalData.topology
        ∀ l, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' l + 1) F.Carrier))
      (v : Fin len → ℝ),
      (∀ l, letI := F.canonicalTopologicalData.topology
        Representation.IsIrreducible (δ l).representation ∧ IsUnitarizable (δ l).representation ∧
          F.canonicalTopologicalData.IsSquareIntegrable (δ l).representation) ∧
      (∀ l, |v l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v l|) ∧
      Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced
        { length := len, size := fun l => n' l + 1, positive := fun _ => Nat.succ_pos _,
          sum_eq := hsum } δ v) := by
    intro i
    obtain ⟨C, δ, v, h₁, h₂, h₃⟩ := href i
    obtain ⟨len, size, pos, sum⟩ := C
    obtain ⟨n', rfl⟩ : ∃ n' : Fin len → ℕ, size = fun l => n' l + 1 :=
      ⟨fun l => size l - 1, funext fun l => (Nat.sub_add_cancel (pos l)).symm⟩
    exact ⟨len, n', sum, δ, v, h₁, h₂, h₃⟩
  choose len n' hsum δ v h using h'
  exact ⟨len, n', hsum, δ, v, fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2⟩

set_option maxHeartbeats 8000000 in
/-- The factorization of the restricted reversal `N(w, w'π', ·)` along `w'λ'` through
`I(J, t)`, typed with target `(ww')π'` as in `HasSegmentDiagramInputs`. -/
theorem segment_reversal_factorization
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    {m : ℕ} (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
    (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier))
    (hδ : ∀ i l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i l).representation ∧ IsUnitarizable (δ i l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation)
    (v : ∀ i, Fin (len i) → ℝ) (hv : ∀ i l, |v i l| < 1 / 2)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced
      (literalRefinementShape n len n' hsum i) (δ i) (v i)))
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData (segmentBlockShape n k))
    (hJ : ∀ i, ∃ A, IsNormalizedValue F ψ ν
        (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
        Fin.revPerm (fun _ => π i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv (J i).representation)) :
    let T := F.canonicalTopologicalData
    let B := permutedShape (segmentShape n k) w'⁻¹
    let π' := permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks T k π)
    let θ := fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)
    let w := segmentReversal k
    let π₂ := permutedBlocks (B := B) w' π'
    let π₃ := permutedBlocks (B := B) (w * w') π'
    let lam := fun t => permutedParameter (B := B) w' (θ t)
    let wlam := fun t => permutedParameter (B := B) (w * w') (θ t)
    let H₂ : RationalFamily π₂ π₃ lam wlam → Prop :=
      IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (B := permutedShape B w') w π₂) lam
    ∃ (D : ∀ t, InducedMap T (permutedShape B w') π₂ (lam t) J t)
      (E : ∀ t, InducedMap T (segmentBlockShape n k) J t π₃ (wlam t))
      (d : CompactChart T (permutedShape B w') π₂ →ₗ[ℂ] CompactChart T (segmentBlockShape n k) J)
      (e : CompactChart T (segmentBlockShape n k) J →ₗ[ℂ]
        CompactChart T (permutedShape B (w * w')) π₃),
      (∀ t, Function.Surjective (D t)) ∧ (∀ t, Function.Injective (E t)) ∧
      (∀ t f, compactRestriction (D t f) = d (compactRestriction f)) ∧
      (∀ t f, compactRestriction (E t f) = e (compactRestriction f)) ∧
      ∀ L, H₂ L → ∀ t, L.IsRegularAt t → L.value t = (E t).comp (D t) := by
  intro T B π' θ w π₂ π₃ lam wlam H₂
  obtain ⟨D, E, d, e, hDs, hEi, hd, he, hfac⟩ :=
    (genericSegmentDiagram_reversalInputs ψ ν n k π refinedIntertwiningAtPoint htemp hπ
      (literalRefinementShape n len n' hsum) δ v
      (fun i l => ⟨(hδ i l).1, (hδ i l).2.2.isAdmissible,
        isTempered_of_isSquareIntegrable (δ i l) (hδ i l).2.2⟩) hv hiso J hJ w' (fun _ => 0)).2
  exact ⟨D, E, d, e, hDs, hEi, hd, he, hfac⟩

set_option maxHeartbeats 8000000 in
/-- The restriction of `N(σ, (ww')π', ·)` along `ww'λ'` has a presentation. -/
theorem segment_final_exists_presentation
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    {m : ℕ} (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
    (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Whittaker.IsGeneric ψ (n i) (π i).representation)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier))
    (hδ : ∀ i l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i l).representation ∧ IsUnitarizable (δ i l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation)
    (v : ∀ i, Fin (len i) → ℝ) (hv : ∀ i l, |v i l| < 1 / 2)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced
      (literalRefinementShape n len n' hsum i) (δ i) (v i)))
    (σ : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hb : ∀ (i : Fin m) (c₁ c₂ : Fin (k i + 1)), c₁ < c₂ →
      σ (segmentPosition k ⟨i, c₁⟩) < σ (segmentPosition k ⟨i, c₂⟩)) :
    let T := F.canonicalTopologicalData
    let B := permutedShape (segmentShape n k) w'⁻¹
    let π' := permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks T k π)
    let θ := fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)
    let w := segmentReversal k
    let π₃ := permutedBlocks (B := B) (w * w') π'
    let π₅ := permutedBlocks (B := B) (σ * w * w') π'
    let wlam := fun t => permutedParameter (B := B) (w * w') (θ t)
    let σwlam := fun t => permutedParameter (B := B) (σ * w * w') (θ t)
    let H₆ : RationalFamily π₃ π₅ wlam σwlam → Prop :=
      IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape B (w * w')) σ π₃) wlam
    ∃ R, H₆ R := by
  intro T B π' θ w π₃ π₅ wlam σwlam H₆
  exact genericSegmentDiagram_exists_finalPresentation refinedIntertwiningAtPoint htemp ψ ν n k π hπ
    (literalRefinementShape n len n' hsum) δ v (fun i l => ⟨(hδ i l).1, (hδ i l).2.2⟩) hv hiso
    w' σ hb

set_option maxHeartbeats 8000000 in
/-- The restriction of `N(σw, w'π', ·)` along `w'λ'` has a presentation. -/
theorem segment_fourth_exists_presentation
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    {m : ℕ} (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
    (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier))
    (hδ : ∀ i l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i l).representation ∧ IsUnitarizable (δ i l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation)
    (v : ∀ i, Fin (len i) → ℝ) (hv : ∀ i l, |v i l| < 1 / 2)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced
      (literalRefinementShape n len n' hsum i) (δ i) (v i)))
    (σ : Equiv.Perm (Fin (∑ i, (k i + 1)))) :
    let T := F.canonicalTopologicalData
    let B := permutedShape (segmentShape n k) w'⁻¹
    let π' := permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks T k π)
    let θ := fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)
    let w := segmentReversal k
    let π₂ := permutedBlocks (B := B) w' π'
    let π₅ := permutedBlocks (B := B) (σ * w * w') π'
    let lam := fun t => permutedParameter (B := B) w' (θ t)
    let σwlam := fun t => permutedParameter (B := B) (σ * w * w') (θ t)
    let H₄ : RationalFamily π₂ π₅ lam σwlam → Prop :=
      IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape B w') (σ * w) π₂) lam
    ∃ Q, H₄ Q := by
  intro T B π' θ w π₂ π₅ lam σwlam H₄
  exact segment_moved_exists_restrictedPresentation ψ ν hcoc htemp n k len n' hsum w' π hπ δ hδ v
    hv hiso (σ * segmentReversal k)

set_option maxHeartbeats 8000000 in
/-- MW §I.11: the fourth operator `N(σw, w'π', w'λ'(s))` of the segment diagram has a nonzero
value at `s`. It is holomorphic on the open set where (a) and (c) hold, by
`segmentDiagram_fourth_isHolomorphicAt`, and `A₅ = A₄ A₁` is nonzero. -/
theorem segment_fourth_exists_value_ne_zero
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (hD : SquareIntegrableSegmentDiagramStatement.{uF, uV})
    {m : ℕ} (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
    (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Whittaker.IsGeneric ψ (n i) (π i).representation)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier))
    (hδ : ∀ i l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i l).representation ∧ IsUnitarizable (δ i l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation)
    (v : ∀ i, Fin (len i) → ℝ) (ε : ℝ) (hv : ∀ i l, |v i l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i l|)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced
      (literalRefinementShape n len n' hsum i) (δ i) (v i)))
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
      -ε < (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k s) j₁ -
        permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k s) j₂).re)
    (hc : ∀ i j : Fin m, i < j → -ε < (s i - s j).re) :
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
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible :=
    ⟨(hπ i).1, (hπ i).2.1⟩
  have hirr' (j : Fin B.length) : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π' j).representation ∧ (π' j).IsAdmissible :=
    hirr _
  have hv₀ (i : Fin m) (l : Fin (len i)) : |v i l| < 1 / 2 := (hv i l).1
  have hL := fun t ht =>
    segment_restricted_holomorphic_ne_zero ψ ν hcoc htemp n k len n' hsum w' π hirr δ hδ v ε hv
      hiso t ht
  have h₂ := fun t =>
    segment_moved_restricted_holomorphic ψ ν hcoc htemp n k len n' hsum w' π hirr δ hδ v hv₀ hiso t
  have himage := fun t ht ht' =>
    segment_restricted_range_eq ψ ν hcoc htemp hD n k len n' hsum w' π hirr δ hδ v ε hv hiso t
      ht ht'
  obtain ⟨D, E, d, e, hDs, hEi, hd, he, hfac⟩ :=
    segment_reversal_factorization ψ ν htemp n k len n' hsum w' π hirr δ hδ v hv₀ hiso J hJ
  have h₆ := segment_final_exists_presentation ψ ν htemp n k len n' hsum w' π hπ δ hδ v hv₀ hiso
    σ hb
  have hQ₄ := segment_fourth_exists_presentation ψ ν hcoc htemp n k len n' hsum w' π hirr δ hδ v
    hv₀ hiso σ
  have h₄ := segmentDiagram_fourth_isHolomorphicAt hcoc ψ ν π' hirr' J w' w σ θ
    (fun j => segmentParameter k 0 ((w'⁻¹)⁻¹ j))
      (fun j i => if i = ((segmentPosition k).symm ((w'⁻¹)⁻¹ j)).1 then 1 else 0)
      (segmentParameter_reindex_affine k fun j => (w'⁻¹)⁻¹ j) (fun t => t) D E hDs hEi d hd hfac h₆ hQ₄ _
    (isOpen_segmentConditions n k w' ε)
    (fun t ht => ⟨(hL t ht.1 w').1, h₂ t, (hL t ht.1 (w * w')).1, (hL t ht.1 (σ * w * w')).1⟩)
    (fun t ht A₂ A₃ hA₂ hA₃ h => by
      let := F.canonicalTopologicalData.topology
      have heq : A₂.range = A₃.range := himage t ht.1 ht.2 A₂ A₃ hA₂ hA₃
      have hmem : A₂ h ∈ A₃.range := heq ▸ (⟨h, rfl⟩ : A₂ h ∈ A₂.range)
      obtain ⟨f, hf⟩ := hmem
      exact ⟨f, fun g => congrArg (fun x => inducedEval x g) hf.symm⟩)
    s ⟨ha, hc⟩
  exact segmentDiagram_fourth_exists_value_ne_zero hcoc ψ ν π' hirr' w' w σ θ s (hL s ha w').1 h₄
    (hL s ha (σ * w * w')).1 (hL s ha (σ * w * w')).2

set_option maxHeartbeats 8000000 in
/-- MW §I.11: for the segment list `π'` of generic representations refined into square-integrable
factors, the full operators and the reversal supply the inputs `HasSegmentDiagramInputs` of the
segment diagram at `s`, under conditions (a), (b) and (c). -/
theorem hasSegmentDiagramInputs_segment
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (hD : SquareIntegrableSegmentDiagramStatement.{uF, uV})
    {m : ℕ} (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
    (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Whittaker.IsGeneric ψ (n i) (π i).representation)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier))
    (hδ : ∀ i l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i l).representation ∧ IsUnitarizable (δ i l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation)
    (v : ∀ i, Fin (len i) → ℝ) (ε : ℝ) (hv : ∀ i l, |v i l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i l|)
    (hiso : ∀ i, Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced
      (literalRefinementShape n len n' hsum i) (δ i) (v i)))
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
      -ε < (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k s) j₁ -
        permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k s) j₂).re)
    (hc : ∀ i j : Fin m, i < j → -ε < (s i - s j).re) :
    HasSegmentDiagramInputs ψ ν (B := permutedShape (segmentShape n k) w'⁻¹)
      (C := segmentBlockShape n k)
      (permutedBlocks (B := segmentShape n k) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π))
      J w' (segmentReversal k) σ
      (fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))
      (fun t => t) s := by
  have hirr (i : Fin m) : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible :=
    ⟨(hπ i).1, (hπ i).2.1⟩
  have hv₀ (i : Fin m) (l : Fin (len i)) : |v i l| < 1 / 2 := (hv i l).1
  obtain ⟨D, E, d, e, hDs, hEi, hd, he, hfac⟩ :=
    segment_reversal_factorization ψ ν htemp n k len n' hsum w' π hirr δ hδ v hv₀ hiso J hJ
  unfold HasSegmentDiagramInputs
  intro T π₂ π₃ π₅ lam wlam σwlam H₁ H₂ H₃ H₄ H₅ H₆
  exact ⟨(segment_restricted_holomorphic_ne_zero ψ ν hcoc htemp n k len n' hsum w' π hirr δ hδ v ε hv
      hiso s ha w').1,
    segment_moved_restricted_holomorphic ψ ν hcoc htemp n k len n' hsum w' π hirr δ hδ v hv₀ hiso s,
    (segment_restricted_holomorphic_ne_zero ψ ν hcoc htemp n k len n' hsum w' π hirr δ hδ v ε hv
      hiso s ha (segmentReversal k * w')).1,
    (segment_restricted_holomorphic_ne_zero ψ ν hcoc htemp n k len n' hsum w' π hirr δ hδ v ε hv
      hiso s ha (σ * segmentReversal k * w')).1,
    segment_fourth_exists_value_ne_zero ψ ν hcoc htemp hD n k len n' hsum w' π hπ δ hδ v ε hv hiso
      J hJ σ hb s ha hc,
    segment_final_exists_presentation ψ ν htemp n k len n' hsum w' π hπ δ hδ v hv₀ hiso σ hb,
    fun A₂ A₃ hA₂ hA₃ => segment_restricted_range_eq ψ ν hcoc htemp hD n k len n' hsum w' π hirr δ
      hδ v ε hv hiso s ha hc A₂ A₃ hA₂ hA₃,
    D, E, d, e, hDs, hEi, hd, he, hfac⟩

set_option maxHeartbeats 4000000 in
/-- MW §I.11: `GenericSegmentDiagramInputsStatement` follows from the normalized cocycle relation,
tempered holomorphy and the square-integrable segment diagram. -/
theorem genericSegmentDiagramInputs (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (hD : SquareIntegrableSegmentDiagramStatement.{uF, uV}) :
    GenericSegmentDiagramInputsStatement.{uF, uV} := by
  intro p hp F ψ ν m n k π hπ ε _ href J hJ σ w' s _ _ _ ha hb hc
  obtain ⟨len, n', hsum, δ, v, hδ, hv, hiso⟩ := exists_literalRefinement n π ε href
  exact hasSegmentDiagramInputs_segment ψ ν hcoc htemp hD n k len n' hsum w' π (fun i => (hπ i).1)
    δ hδ v ε hv hiso J hJ σ hb s ha hc

/-- MW §I.11, `GenericSegmentDiagramStatement`, from the normalized cocycle relation, tempered
holomorphy and the square-integrable segment diagram. -/
theorem genericSegmentDiagram_of_squareIntegrable (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (hD : SquareIntegrableSegmentDiagramStatement.{uF, uV}) :
    GenericSegmentDiagramStatement.{uF, uV} :=
  genericSegmentDiagram_of_inputs hcoc (genericSegmentDiagramInputs hcoc htemp hD)

end Langlands.NormalizedIntertwining
