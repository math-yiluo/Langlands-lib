import Langlands.Shimura.PEL.HarrisKottwitzLevelHeckeIsolation
import Langlands.Shimura.PEL.HarrisKottwitzLevelMultiplicity
import Langlands.Shimura.PEL.HarrisKottwitzSpectralRegrouping
import Langlands.Shimura.PEL.HarrisRealFinitePartIrreducibility

/-! # Regrouping Harris traces by infinitesimal class -/

noncomputable section

open MeasureTheory NumberField Langlands.Archimedean Langlands.GroupScheme
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisHilbertSpectrum

open KottwitzGlobal KottwitzReal Langlands.Global Langlands.Global.RestrictionSplitCentre
  Langlands.Shimura.LevelHecke Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}
  {hG : IsConnectedReductive D.rationalGroupScheme} (S : D.HarrisHilbertSpectrum C hG)

local notation "σ" => D.rationalInvolution
local notation "G₁" => normOne σ

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type*} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
  {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
  {K : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints}
  (column : ∀ i : S.levelCharacterIndices χ K, S.LevelColumn χ K i.val)
  {U : Type} [AddCommGroup U] [Module ℂ U]
  (π : Representation ℂ D.rationalInvolution.FiniteAdelicPoints U)
  [Fintype (S.finiteTypeIndices ρ column π)]

local notation "I" => S.finiteTypeIndices ρ column π

/-- The dual-character columns of a fixed finite type in the infinitesimal class of `P`. -/
def infinitesimalClassIndices (P : RealRepresentation.{0, 0, 0, 0} D C) : Finset I := by
  classical
  exact Finset.univ.filter fun i => P.IsInfinitesimallyEquivalent (column i.val.val).real

@[simp]
theorem mem_infinitesimalClassIndices {P : RealRepresentation.{0, 0, 0, 0} D C} {i : I} :
    i ∈ S.infinitesimalClassIndices ρ column π P ↔
      P.IsInfinitesimallyEquivalent (column i.val.val).real := by
  classical
  simp [infinitesimalClassIndices]

variable [CompactSpace (CanonicalQuotient ℚ D.rationalGroupScheme)]
  (hD : D.IsDivision) (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished) (hχ : Continuous χ)
  (hπa : IsAdmissible π) (hπi : π.IsIrreducible) (hfix : fixedVectors π K.subgroup ≠ ⊥)

include hD hr hχ hπa hπi hfix

/-- On the dual infinitesimal character, the cardinality of the class of columns is the
Harris multiplicity. -/
theorem automorphicMultiplicity_eq_card_infinitesimalClassIndices
    (P : RealRepresentation.{0, 0, 0, 0} D C)
    (hP : HasCentralCharacter σ P.linearAction χ⁻¹)
    (hdual : HasDualInfinitesimalCharacter D C ρ P) :
    automorphicMultiplicity D C P π = (S.infinitesimalClassIndices ρ column π P).card := by
  classical
  have hχinv : Continuous (χ⁻¹ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ) := hχ.inv
  obtain ⟨c, hc⟩ := D.exists_scaleCharacterExponent χ⁻¹ hχinv
  let idx : I ↪ S.Index :=
    ⟨fun i => i.val.val.val, Subtype.val_injective.comp
      (Subtype.val_injective.comp Subtype.val_injective)⟩
  let s := S.infinitesimalClassIndices ρ column π P
  have hI (i : S.Index) : i ∈ s.map idx ↔
      (∃ h : i ∈ S.levelCharacterIndices χ K,
        P.IsInfinitesimallyEquivalent (column ⟨i, h⟩).real) ∧
          Nonempty (π.Equiv (S.finiteAction χ i)) := by
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact ⟨⟨j.val.val.property, (S.mem_infinitesimalClassIndices ρ column π).mp hj⟩,
        j.property⟩
    · rintro ⟨⟨hi, he⟩, hp⟩
      let j : S.levelCharacterIndices χ K := ⟨i, hi⟩
      let k : S.dualLevelIndices ρ column := ⟨j, he.symm.hasDualInfinitesimalCharacter ρ hdual⟩
      let l : I := ⟨k, hp⟩
      exact Finset.mem_map.mpr ⟨l, (S.mem_infinitesimalClassIndices ρ column π).mpr he, rfl⟩
  have hirr := harrisRealFinitePartIrreducibility D C hr χ⁻¹ P hP
  have hcol (i : S.levelCharacterIndices χ K) :
      IsIrreducibleGKModule (column i).real.compactAction (column i).real.lie :=
    harrisRealFinitePartIrreducibility D C hr χ⁻¹ (column i).real (column i).character
  exact (S.automorphicMultiplicity_eq_card_of_levelColumns χ hD hχ hc π hπa hπi P hirr
    K hfix hP column hcol (s.map idx) hI).trans (Finset.card_map idx)

/-- Regroup the isolated column traces using a list of representatives for the nonzero
multiplicity classes. -/
theorem sum_finiteTypeIndices_trace_eq_sum_automorphicMultiplicity_mul_trace
    {r : ℕ} (P : Fin r → RealRepresentation.{0, 0, 0, 0} D C)
    (hsep : Pairwise fun j k => ¬ (P j).IsInfinitesimallyEquivalent (P k))
    (hP : ∀ j, (P j).IsUnitaryOnNormOne ∧ HasCentralCharacter σ (P j).linearAction χ⁻¹)
    (hcover : ∀ Q : RealRepresentation.{0, 0, 0, 0} D C,
      HasCentralCharacter σ Q.linearAction χ⁻¹ → HasDualInfinitesimalCharacter D C ρ Q →
        automorphicMultiplicity D C Q π ≠ 0 → ∃ j, Q.IsInfinitesimallyEquivalent (P j))
    {mr : Measure G₁} {f : D.rationalInvolution.Points ℝ → ℂ}
    (hvan : ∀ Q : RealRepresentation.{0, 0, 0, 0} D C,
      HasCentralCharacter σ Q.linearAction χ⁻¹ → ¬ HasDualInfinitesimalCharacter D C ρ Q →
        Q.HasTrace mr f 0)
    (tr : S.dualLevelIndices ρ column → ℂ) (t : Fin r → ℂ)
    (htr : ∀ i, (column i.val).real.HasTrace mr f (tr i))
    (ht : ∀ j, (P j).HasTrace mr f (t j)) :
    ∑ i : I, tr i.val = ∑ j, (automorphicMultiplicity D C (P j) π : ℂ) * t j := by
  classical
  let col (i : I) := (column i.val.val).real
  have hcount (Q : RealRepresentation.{0, 0, 0, 0} D C)
      (hQ : HasCentralCharacter σ Q.linearAction χ⁻¹)
      (hdual : HasDualInfinitesimalCharacter D C ρ Q) :
      automorphicMultiplicity D C Q π = (S.infinitesimalClassIndices ρ column π Q).card :=
    S.automorphicMultiplicity_eq_card_infinitesimalClassIndices ρ column π hD hr hχ hπa hπi hfix Q hQ hdual
  have hmatch (i : I) : ∃ j, (col i).IsInfinitesimallyEquivalent (P j) := by
    refine hcover (col i) (column i.val.val).character i.val.property ?_
    rw [hcount (col i) (column i.val.val).character i.val.property]
    exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨i, (S.mem_infinitesimalClassIndices ρ column π).mpr
      (RealRepresentation.IsInfinitesimallyEquivalent.refl (col i))⟩)
  choose b hb using hmatch
  have hclass (i : I) (j : Fin r) : b i = j ↔ (P j).IsInfinitesimallyEquivalent (col i) := by
    constructor
    · rintro rfl
      exact (hb i).symm
    · intro h
      by_contra hn
      exact hsep hn ((hb i).symm.trans h.symm)
  have hfiber (j : Fin r) : Finset.univ.filter (fun i => b i = j) =
      S.infinitesimalClassIndices ρ column π (P j) := by
    ext i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, mem_infinitesimalClassIndices] using
      hclass i j
  have htrace (i : I) (j : Fin r) (he : (P j).IsInfinitesimallyEquivalent (col i)) :
      tr i.val = t j := by
    have hirr := harrisRealFinitePartIrreducibility D C hr χ⁻¹ (P j) (hP j).2
    have heq := he.isEquivalent_of_irreducibleGKModule hr (hP j).1 (column i.val.val).unitary
      (hP j).2 (column i.val.val).character hirr
    exact RealRepresentation.hasTrace_unique (htr i.val) ((heq.hasTrace_iff mr f (t j)).mp (ht j))
  calc
    ∑ i : I, tr i.val = ∑ j, ∑ i ∈ Finset.univ with b i = j, tr i.val :=
      (Finset.sum_fiberwise Finset.univ b (fun i => tr i.val)).symm
    _ = ∑ j, (automorphicMultiplicity D C (P j) π : ℂ) * t j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : HasDualInfinitesimalCharacter D C ρ (P j)
      · rw [hfiber, hcount (P j) (hP j).2 hj]
        calc
          _ = ∑ _ ∈ S.infinitesimalClassIndices ρ column π (P j), t j :=
            Finset.sum_congr rfl fun i hi => htrace i j
              ((S.mem_infinitesimalClassIndices ρ column π).mp hi)
          _ = _ := by simp [nsmul_eq_mul]
      · rw [RealRepresentation.hasTrace_unique (ht j) (hvan (P j) (hP j).2 hj), mul_zero]
        refine Finset.sum_eq_zero fun i hi => ?_
        exact (hj (((hclass i j).mp (Finset.mem_filter.mp hi).2).hasDualInfinitesimalCharacter
          ρ i.val.property)).elim

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisHilbertSpectrum
