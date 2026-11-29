import Langlands.Representation.Aubert.AlternatingOperator
import Langlands.Representation.Aubert.WholeShape
import Langlands.Representation.CuspidalSupport.IrreducibleLeviAdmissibilityProof
import Langlands.Representation.Induction.CharacterVanishing
import Langlands.Representation.Smooth.Admissibility.FiniteLengthProof
import Langlands.Representation.Character.ExactK0Character
import Langlands.Representation.Smooth.IrreducibleGrothendieckProof

/-! # The Aubert operator on regular elliptic character values -/

noncomputable section

namespace Langlands.JacquetLanglands

open GeneralLinear LocalFieldTopology Parabolic MeasureTheory HarmonicAnalysis

universe uF uV uX

section LocalValues

variable {X : Type uX} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} {g : X} {D E : Distribution X} {c d : ℂ}

private theorem localValue_zero : HasLocalValue μ (0 : Distribution X) g 0 :=
  ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => by simp⟩

private theorem localValue_add (hD : HasLocalValue μ D g c) (hE : HasLocalValue μ E g d) :
    HasLocalValue μ (D + E) g (c + d) := by
  obtain ⟨U, hU, hgU, hf⟩ := hD
  obtain ⟨V, hV, hgV, hf'⟩ := hE
  refine ⟨U ∩ V, hU.inter hV, ⟨hgU, hgV⟩, ?_⟩
  intro f hs
  rw [LinearMap.add_apply, hf f (hs.trans Set.inter_subset_left),
    hf' f (hs.trans Set.inter_subset_right), add_mul]

private theorem localValue_int_smul (m : ℤ) (hD : HasLocalValue μ D g c) :
    HasLocalValue μ (m • D) g ((m : ℂ) * c) := by
  obtain ⟨U, hU, hgU, hf⟩ := hD
  refine ⟨U, hU, hgU, ?_⟩
  intro f hs
  rw [← Int.cast_smul_eq_zsmul ℂ, LinearMap.smul_apply, smul_eq_mul, hf f hs, mul_assoc]

private theorem localValue_sum_zero {ι : Type*} (s : Finset ι) (v : ι → Distribution X)
    (h : ∀ i ∈ s, HasLocalValue μ (v i) g 0) :
    HasLocalValue μ (∑ i ∈ s, v i) g 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using localValue_zero (μ := μ) (g := g)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa only [add_zero] using localValue_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end LocalValues

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)

/-- Normalized parabolic induction of an irreducible smooth representation of a
proper standard Levi has character zero at every regular elliptic element: the
irreducible Levi representation is admissible, and the published vanishing
theorem for induction from a proper standard parabolic applies. -/
theorem hasCharacterValue_normalizedParabolicInduction_zero_of_irreducible
    {n : ℕ} (B : BlockShape n) (hB : 1 < B.length) :
    letI := T.topology
    letI := T.valuativeRel
    haveI := T.localField
    haveI := T.generalLinearT2Space n
    haveI := T.generalLinearLocallyCompactSpace n
    haveI := generalLinear_totallyDisconnectedSpace F.Carrier n
    ∀ (σ : SmoothRep.{0, uF, max uF uV} ℂ (B.Levi F.Carrier)) (hσ : σ.IsIrreducible)
      (g : GeneralLinear n F.Carrier), IsRegularElliptic g →
      let A := (T.normalizedParabolicInductionFunctor B).obj σ
      let hA := normalizedInductionK0_hasFiniteLength.{uF, uV} F T B σ
        (SmoothRep.hasFiniteLength_of_isIrreducible hσ)
      HasCharacterValue A.representation (glFiniteLengthAdmissibility F T n A hA) g 0 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro σ hσ g hg
  exact properParabolicCharacterVanishing F.Carrier n B hB _ σ.representation
    (CuspidalSupport.irreducibleLeviAdmissibility F T n B σ hσ) _ g hg

/-- Every virtual class induced from a proper standard Levi has zero regular
elliptic character. -/
private theorem localValue_normalizedInductionK0_zero {n : ℕ} (B : BlockShape n)
    (hB : 1 < B.length) :
    letI := T.topology
    letI := T.valuativeRel
    haveI := T.localField
    haveI := T.generalLinearT2Space n
    haveI := T.generalLinearLocallyCompactSpace n
    haveI := generalLinear_totallyDisconnectedSpace F.Carrier n
    haveI := generalLinear_secondCountableTopology F.Carrier n
    letI : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
    haveI : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear n F.Carrier)) [μ.IsHaarMeasure]
      (x : B.FiniteLengthGrothendieckGroup.{uV, uF} F.Carrier)
      (g : GeneralLinear n F.Carrier), IsRegularElliptic g →
      HasLocalValue μ (Character.exactK0DistributionCharacter μ
        (glFiniteLengthAdmissibility F T n) (normalizedInductionK0 F T B x)) g 0 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := generalLinear_t2Space F.Carrier n
  let := generalLinear_locallyCompactSpace F.Carrier n
  let := generalLinear_totallyDisconnectedSpace F.Carrier n
  let := generalLinear_secondCountableTopology F.Carrier n
  let _ : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
  let _ : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
  intro μ _ x g hg
  classical
  obtain ⟨v, rfl⟩ := (B.irreducibleGrothendieckStatement.{uV, uF} F.Carrier).2 x
  induction v using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using localValue_zero (μ := μ) (g := g)
  | add v w hv hw => simpa only [map_add, add_zero] using localValue_add hv hw
  | single i m =>
    obtain ⟨σ, hσ, rfl⟩ := SmoothRep.IrreducibleIsoClass.exists_eq i
    let hσfin := SmoothRep.hasFiniteLength_of_isIrreducible hσ
    let hA := normalizedInductionK0_hasFiniteLength.{uF, uV} F T B σ hσfin
    rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, map_zsmul]
    change HasLocalValue μ
      (m • Character.exactK0DistributionCharacter μ (glFiniteLengthAdmissibility F T n)
        (normalizedInductionK0 F T B
          (B.realizeIrreducibles F.Carrier (VirtualRepresentation.generator
            (SmoothRep.irreducibleIsoClass σ hσ))))) g 0
    rw [B.realizeIrreducibles_generator_irreducibleIsoClass F.Carrier σ hσ hσfin,
      normalizedInductionK0_finiteLengthClass F T B σ hσfin hA]
    change HasLocalValue μ
      (m • Character.exactK0DistributionCharacter μ (glFiniteLengthAdmissibility F T n)
        (SmoothRep.FiniteLengthGrothendieckGroup.ofRepresentation
          ((T.normalizedParabolicInductionFunctor B).obj σ) hA)) g 0
    rw [Character.exactK0DistributionCharacter_ofRepresentation]
    have h := hasCharacterValue_normalizedParabolicInduction_zero_of_irreducible.{uF, uV}
      F T B hB σ hσ g hg μ
    simpa only [mul_zero] using localValue_int_smul m h

private theorem one_lt_length_of_ne_oneBlock {n : ℕ} (hn : 0 < n) (B : BlockShape n)
    (hB : B ≠ CuspidalSupport.LeviAdmissibility.oneBlock n hn) : 1 < B.length := by
  have hlen : 0 < B.length := by
    simpa only [BlockShape.toComposition, Composition.length, List.length_ofFn] using
      (B.toComposition.length_pos_iff.mpr hn)
  by_contra! hle
  apply hB
  apply BlockShape.cuts_injective
  have hcuts (D : BlockShape n) (hD : D.length = 1) : D.cuts = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [D.cuts_card, hD]
  exact (hcuts B (by omega)).trans (hcuts _ rfl).symm

private abbrev aubertLocalValue (n : ℕ) : Prop :=
    letI := T.topology
    letI := T.valuativeRel
    haveI := T.localField
    haveI := T.generalLinearT2Space n
    haveI := T.generalLinearLocallyCompactSpace n
    haveI := generalLinear_totallyDisconnectedSpace F.Carrier n
    haveI := generalLinear_secondCountableTopology F.Carrier n
    letI : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
    haveI : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear n F.Carrier)) [μ.IsHaarMeasure]
      (x : GeneralLinear.FiniteLengthGrothendieckGroup.{uV, uF} n F.Carrier)
      (g : GeneralLinear n F.Carrier) (c : ℂ), IsRegularElliptic g →
      HasLocalValue μ (Character.exactK0DistributionCharacter μ
        (glFiniteLengthAdmissibility.{uF, max uF uV} F T n) x) g c →
      HasLocalValue μ (Character.exactK0DistributionCharacter μ
        (glFiniteLengthAdmissibility.{uF, max uF uV} F T n)
        (Aubert.alternatingOperator.{uF, uV} F T n x)) g ((-1) ^ (n - 1) * c)

/-- On regular elliptic elements the unadjusted alternating induction–Jacquet
operator multiplies the character by `(-1)^(n-1)`. -/
theorem localValue_alternatingOperator {n : ℕ} (hn : 0 < n) :
    aubertLocalValue.{uF, uV} F T n := by
  unfold aubertLocalValue
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := generalLinear_t2Space F.Carrier n
  let := generalLinear_locallyCompactSpace F.Carrier n
  let := generalLinear_totallyDisconnectedSpace F.Carrier n
  let := generalLinear_secondCountableTopology F.Carrier n
  let _ : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
  let _ : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
  intro μ _ x g c hg hc
  classical
  let C := Character.exactK0DistributionCharacter μ
    (glFiniteLengthAdmissibility.{uF, max uF uV} F T n)
  change HasLocalValue μ (C x) g c at hc
  change HasLocalValue μ (C (Aubert.alternatingOperator F T n x)) g _
  let : Fintype (BlockShape n) := Fintype.ofFinite _
  let B₀ := CuspidalSupport.LeviAdmissibility.oneBlock n hn
  have h₀ : B₀.length = 1 := rfl
  have hwhole : normalizedInductionK0 F T B₀ (normalizedJacquetK0 F T B₀ x) = x :=
    LinearMap.congr_fun (Aubert.inductionJacquetK0_of_length_eq_one F T B₀ h₀) x
  let v : BlockShape n → GeneralLinear.FiniteLengthGrothendieckGroup.{uV, uF} n F.Carrier :=
    fun B => (-1 : ℤ) ^ (n - B.length) •
      normalizedInductionK0 F T B (normalizedJacquetK0 F T B x)
  have h₀mem : B₀ ∈ (Finset.univ : Finset (BlockShape n)) := Finset.mem_univ _
  have hp (B : BlockShape n) (hB : B ∈ (Finset.univ : Finset (BlockShape n)).erase B₀) :
      HasLocalValue μ (C (v B)) g 0 := by
    have hproper := one_lt_length_of_ne_oneBlock hn B (Finset.mem_erase.mp hB).1
    have hv := localValue_normalizedInductionK0_zero.{uF, uV} F T B hproper μ
      (normalizedJacquetK0 F T B x) g hg
    simpa only [v, map_zsmul, mul_zero] using
      localValue_int_smul ((-1 : ℤ) ^ (n - B.length)) hv
  have hsum : Aubert.alternatingOperator F T n x =
      (∑ B ∈ (Finset.univ : Finset (BlockShape n)).erase B₀, v B) + v B₀ := by
    exact (Aubert.alternatingOperator_apply F T n x).trans (Finset.sum_erase_add _ v h₀mem).symm
  let proper := (Finset.univ : Finset (BlockShape n)).erase B₀
  have hs := localValue_sum_zero proper (fun B => C (v B)) hp
  have ht : HasLocalValue μ (C (v B₀)) g ((-1) ^ (n - 1) * c) := by
    simpa only [v, hwhole, h₀, map_zsmul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
      localValue_int_smul ((-1 : ℤ) ^ (n - 1)) hc
  have hdist : C (Aubert.alternatingOperator F T n x) =
      (∑ B ∈ proper, C (v B)) + C (v B₀) := by
    calc
      _ = C ((∑ B ∈ proper, v B) + v B₀) := congrArg C hsum
      _ = C (∑ B ∈ proper, v B) + C (v B₀) := map_add C _ _
      _ = _ := congrArg (fun D => D + C (v B₀)) (map_sum C v proper)
  exact hdist.symm ▸ (by simpa only [zero_add] using localValue_add hs ht)

end Langlands.JacquetLanglands
