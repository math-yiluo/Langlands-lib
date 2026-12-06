import Langlands.BaseChange.NormalizedInductionJacquetTrivial
import Langlands.BaseChange.SignedWeylDoubleCosetCount
import Langlands.BaseChange.TrivialInductionParahoricFixed
import Langlands.JacquetLanglands.TransferInputs.AubertEllipticCharacter
import Langlands.Representation.Character.CornerTrace
import Langlands.Representation.Smooth.FixedVectors.Definitions

/-! # Parahoric dimensions of the Aubert image of a trivial line -/

noncomputable section

open MeasureTheory ValuativeRel Langlands.GeneralLinear Langlands.Hecke Langlands.Geometric
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

universe u v

open Classical in
/-- A finite-length representation whose class is the alternating
induction–Jacquet image of a trivial line has exactly the Steinberg
dimensions on the standard parahorics. -/
def AubertTrivialParahoricFixedStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData) (n : ℕ), 0 < n →
    letI := T.topology
    letI := T.valuativeRel
    haveI := T.localField
    ∀ (π : 𝒪[F.Carrier]), Irreducible π →
    ∀ (A S : SmoothRep.{0, u, max u v} ℂ (GeneralLinear n F.Carrier))
      (hA : A.HasFiniteLength) (hS : S.HasFiniteLength),
      (∀ g x, A.representation g x = x) → Module.finrank ℂ A = 1 →
      Aubert.alternatingOperator.{u, v} F T n
        (SmoothRep.FiniteLengthGrothendieckGroup.ofRepresentation A hA) =
        SmoothRep.FiniteLengthGrothendieckGroup.ofRepresentation S hS →
      ∀ C : BlockShape n,
        Module.finrank ℂ (fixedVectors S.representation (J0 F.Carrier (blkOf C))) =
          if C = BlockShape.singletons n then 1 else 0

/-- Evaluate the exact Grothendieck-group identity against the normalized
parahoric indicator, and evaluate the resulting signed Weyl count. -/
theorem aubertTrivialParahoricFixed : AubertTrivialParahoricFixedStatement.{u, v} := by
  classical
  intro p _ F T n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro π hπ A S hA hS htriv hline hK C
  let G := GeneralLinear (m + 1) F.Carrier
  let := T.generalLinearT2Space (m + 1)
  let := T.generalLinearLocallyCompactSpace (m + 1)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier (m + 1)
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let K : OpenSubgroup G := ⟨J0 F.Carrier (blkOf C), SubfieldOrbitalDescent.isOpen_J0 hπ C⟩
  have hKc : IsCompact (K : Set G) := SubfieldOrbitalDescent.isCompact_J0 hπ C
  let f : SchwartzBruhat G := HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ K hKc)
  let adm := glFiniteLengthAdmissibility.{u, max u v} F T (m + 1)
  let Θ := Character.exactK0DistributionCharacter μ adm
  let : Fintype (BlockShape (m + 1)) := Fintype.ofFinite _
  let R (B : BlockShape (m + 1)) :=
    (T.normalizedParabolicInductionFunctor.{u, max u v} B).obj
      ((T.normalizedJacquetFunctor.{u, max u v} B).obj A)
  have hR (B : BlockShape (m + 1)) : (R B).HasFiniteLength :=
    Aubert.normalizedInductionJacquet_hasFiniteLength.{u, v} F T A hA B
  have hdim (B : BlockShape (m + 1)) :
      Module.finrank ℂ (fixedVectors (R B).representation K.toSubgroup) =
        Nat.card (MinimalRepresentatives B C) := by
    obtain ⟨e⟩ := normalizedInductionJacquetTrivial.{u, max u v}
      p F T (m + 1) B A A.representation htriv hline
    exact (fixedVectorsEquiv e K.toSubgroup).finrank_eq.trans
      (finrank_trivialInduction_parahoricFixed F.Carrier π hπ m B C)
  have htrace (X : SmoothRep.{0, u, max u v} ℂ G) (hX : X.HasFiniteLength) :
      Θ (SmoothRep.FiniteLengthGrothendieckGroup.ofRepresentation X hX) f =
        (Module.finrank ℂ (fixedVectors X.representation K.toSubgroup) : ℂ) := by
    change Character.exactK0DistributionCharacter μ adm
      (SmoothRep.FiniteLengthGrothendieckGroup.ofRepresentation X hX) f = _
    rw [Character.exactK0DistributionCharacter_ofRepresentation]
    let hadm : IsAdmissible X.representation := adm X hX
    change Character.distribution μ X.representation hadm
      ((μ.real (K : Set G) : ℂ)⁻¹ • TestFunction.subgroupIndicator K hKc) = _
    rw [map_smul, Character.distribution_subgroupIndicator μ X.representation hadm K hKc,
      smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (HeckeAlgebra.compactOpen_complex_mass_ne_zero μ K hKc), one_mul]
  have halt := Aubert.alternatingOperator_finiteLengthClass_of_hasFiniteLength.{u, v}
    F T (m + 1) A hA hR
  have halt' :
      SmoothRep.FiniteLengthGrothendieckGroup.ofRepresentation S hS =
        ∑ B : BlockShape (m + 1), ((-1 : ℤ) ^ ((m + 1) - B.length)) •
          SmoothRep.FiniteLengthGrothendieckGroup.ofRepresentation (R B) (hR B) :=
    hK.symm.trans halt
  have hsum :
      (Module.finrank ℂ (fixedVectors S.representation K.toSubgroup) : ℂ) =
        ∑ B : BlockShape (m + 1), (-1 : ℂ) ^ ((m + 1) - B.length) *
          (Nat.card (MinimalRepresentatives B C) : ℂ) := by
    rw [← htrace S hS, halt', map_sum, LinearMap.sum_apply]
    simp only [map_zsmul, LinearMap.smul_apply, htrace, hdim, ← Int.cast_smul_eq_zsmul ℂ,
      Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul]
  have hcount := signedWeylDoubleCosetCount (m + 1) C
  have heq : (Module.finrank ℂ (fixedVectors S.representation K.toSubgroup) : ℂ) =
      if C = BlockShape.singletons (m + 1) then 1 else 0 := by
    rw [hsum]
    by_cases h : C = BlockShape.singletons (m + 1)
    · rw [ite_eq_left h] at hcount ⊢
      exact_mod_cast hcount
    · rw [ite_eq_right h] at hcount ⊢
      exact_mod_cast hcount
  by_cases h : C = BlockShape.singletons (m + 1)
  · rw [ite_eq_left h] at heq ⊢
    exact_mod_cast heq
  · rw [ite_eq_right h] at heq ⊢
    exact_mod_cast heq

end Langlands.BaseChange
