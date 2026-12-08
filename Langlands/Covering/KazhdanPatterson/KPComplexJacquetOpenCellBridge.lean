import Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement
import Langlands.Global.RankinSelberg.ComplexJacquetUniformContinuation
import Langlands.Global.RankinSelberg.ComplexJacquetChamberConvergence
import Langlands.Representation.RankinSelberg.ConjugateEpsilonFactors

/-!
# The Kazhdan–Patterson Jacquet integral of `GL_r(ℂ)` as an open-cell integral

Comparison of the conventions of `KPComplexJacquetFunctionalEquationStatement` with those of the
complex Jacquet integral in `Langlands.Global.RankinSelberg`.
-/

noncomputable section

open MeasureTheory ComplexConjugate

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean
open Langlands.GeneralLinear (InversionRoot inversionCoordinates UpperEntryPair upperEntryCoordinates
  upperEntryProductMeasure weylLong)
open Langlands.LocalFactor.Archimedean (complexStandardMeasure complexStandardCharacter
  complexScaledCharacter)
open Langlands.Archimedean.ComplexGramFormula (phaseUnit phaseUnit_val norm_phaseUnit)
open Langlands.Archimedean.ComplexPartialJacquet (IsPhasePower IsStrictlyDominant)
open Langlands.Global.RankinSelbergGlobal
open Langlands.Global.RankinSelbergGlobal.ComplexCompactProfileFamily (characterList)
open Langlands.Global.RankinSelbergGlobal.ComplexGodementJacquetComparison (openCellIntegral)
open Langlands.Global.RankinSelbergGlobal.ComplexJacquetChamberHolomorphic (chamber)
open Langlands.Global.RankinSelbergGlobal.ComplexJacquetUnipotentMeasure (entryHaar)

local instance kpBridgeUnipotentMeasurable (m : ℕ) :
    MeasurableSpace (GeneralLinear.upperUnipotent m ℂ) := borel _
local instance kpBridgeUnipotentBorel (m : ℕ) : BorelSpace (GeneralLinear.upperUnipotent m ℂ) :=
  ⟨rfl⟩

/-! ### Characters -/

/-- The exponents `sᵢ` of the family `kpComplexCharacterFamily k s`, extended by `0`. -/
def kpExponent {r : ℕ} (s : Fin r → ℂ) (l : ℕ) : ℂ :=
  if h : l < r then s ⟨l, h⟩ else 0

/-- The weights `kᵢ` of the family `kpComplexCharacterFamily k s`, extended by `0`. -/
def kpWeight {r : ℕ} (k : Fin r → ℤ) (l : ℕ) : ℤ :=
  if h : l < r then k ⟨l, h⟩ else 0

theorem kpComplexCharacter_phaseUnit (k : ℤ) (s : ℂ) (z : ℂˣ) :
    kpComplexCharacter k s (phaseUnit z) = ((phaseUnit z : ℂˣ) : ℂ) ^ k := by
  have h1 : ‖((phaseUnit z : ℂˣ) : ℂ)‖ = 1 := norm_phaseUnit z
  simp [kpComplexCharacter, h1]

theorem kpComplexCharacterFamily_isPhasePower {r : ℕ} (k : Fin r → ℤ) (s : Fin r → ℂ) :
    IsPhasePower (kpComplexCharacterFamily k s) (kpExponent s) where
  eq l z := by
    unfold kpComplexCharacterFamily kpExponent
    split_ifs with h
    · rw [kpComplexCharacter_phaseUnit]
      simp only [kpComplexCharacter, phaseUnit_val]
    · simp
  one l := by
    unfold kpComplexCharacterFamily
    split_ifs with h
    · simp [kpComplexCharacter]
    · rfl
  norm_phase l z := by
    unfold kpComplexCharacterFamily
    split_ifs with h
    · rw [kpComplexCharacter_phaseUnit, norm_zpow, norm_phaseUnit, one_zpow]
    · simp

theorem kpComplexCharacterFamily_phaseUnit {r : ℕ} (k : Fin r → ℤ) (s : Fin r → ℂ) (l : ℕ)
    (z : ℂˣ) :
    kpComplexCharacterFamily k s l (phaseUnit z) = ((phaseUnit z : ℂˣ) : ℂ) ^ (kpWeight k l) := by
  unfold kpComplexCharacterFamily kpWeight
  split_ifs with h
  · exact kpComplexCharacter_phaseUnit _ _ _
  · simp

theorem characterList_eq_ofFn {r : ℕ} (k : Fin r → ℤ) (s : Fin r → ℂ) :
    characterList k s =
      List.ofFn fun i : Fin r => characterOfParams (kpWeight k i) (kpExponent s i) := by
  unfold characterList kpWeight kpExponent
  congr 1
  funext i
  simp

theorem complexPositionCharacter_characterList {r : ℕ} (k : Fin r → ℤ) (s : Fin r → ℂ)
    (j : Fin r) (z : ℂˣ) :
    complexPositionCharacter (characterList k s) j z = kpComplexCharacterFamily k s j z := by
  rw [characterList_eq_ofFn]
  exact ComplexBlockLanglandsQuotient.complexPositionCharacter_ofFn_params
    (kpComplexCharacterFamily_isPhasePower k s) (kpComplexCharacterFamily_phaseUnit k s) j z

/-- The principal series of `kpComplexCharacterFamily k s` is the complex standard module of the
characters `characterOfParams (kᵢ) (sᵢ)`. -/
theorem principalSeries_kpComplexCharacterFamily {r : ℕ} (k : Fin r → ℤ) (s : Fin r → ℂ) :
    principalSeries ℂ r (kpComplexCharacterFamily k s) =
      complexStandardModule r (characterList k s) :=
  ComplexBlockLanglandsQuotient.principalSeries_congr fun j z =>
    (complexPositionCharacter_characterList k s j z).symm

theorem kFiniteFunctions_kpComplexCharacterFamily {r : ℕ} (k : Fin r → ℤ) (s : Fin r → ℂ) :
    kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k s)) (unitaryCompact ℂ r) =
      Automorphic.complexStandardKFinite r (characterList k s) := by
  rw [principalSeries_kpComplexCharacterFamily]

/-! ### The dominant region -/

theorem mem_kpComplexDominantRegion_iff_chamber {r : ℕ} (s : Fin (r + 1) → ℂ) :
    s ∈ kpComplexDominantRegion (r + 1) ↔ s ∈ chamber r := by
  constructor
  · intro h i
    have := h i.castSucc i.succ Fin.castSucc_lt_succ
    rw [Complex.sub_re] at this
    linarith
  · intro h i j hij
    rw [Complex.sub_re, sub_pos]
    -- the real parts decrease along consecutive indices
    have key : ∀ (d : ℕ) (i : Fin (r + 1)) (hd : i.val + d + 1 < r + 1),
        (s ⟨i.val + d + 1, hd⟩).re < (s i).re := by
      intro d
      induction d with
      | zero =>
        intro i hd
        have hi : i.val < r := by omega
        have := h ⟨i.val, hi⟩
        simpa [Fin.succ, Fin.castSucc] using this
      | succ d ih =>
        intro i hd
        have h1 := ih i (by omega)
        have hi : i.val + d + 1 < r := by omega
        have h2 := h ⟨i.val + d + 1, hi⟩
        have e1 : (Fin.succ (⟨i.val + d + 1, hi⟩ : Fin r)) = ⟨i.val + (d + 1) + 1, hd⟩ := by
          ext; simp; omega
        have e2 : (Fin.castSucc (⟨i.val + d + 1, hi⟩ : Fin r)) = ⟨i.val + d + 1, by omega⟩ := by
          ext; simp
        rw [e1, e2] at h2
        exact h2.trans h1
    have hd : i.val + (j.val - i.val - 1) + 1 < r + 1 := by omega
    have := key (j.val - i.val - 1) i hd
    have hj : (⟨i.val + (j.val - i.val - 1) + 1, hd⟩ : Fin (r + 1)) = j := by
      ext; simp; omega
    rwa [hj] at this

theorem isStrictlyDominant_kpExponent {r : ℕ} {s : Fin (r + 1) → ℂ}
    (hs : s ∈ kpComplexDominantRegion (r + 1)) : IsStrictlyDominant (kpExponent s) r := by
  intro l hl
  have h1 : l + 1 < r + 1 := by omega
  have h2 : l < r + 1 := by omega
  have := hs ⟨l, h2⟩ ⟨l + 1, h1⟩ (by simp [Fin.lt_def])
  rw [Complex.sub_re, sub_pos] at this
  simp only [kpExponent, h1, h2, ↓reduceDIte]
  exact this

/-! ### The Jacquet integral -/

/-- Every strictly upper pair is an inversion root of the reversal permutation. -/
theorem isInversionRoot_revPerm {n : ℕ} (ij : Fin n × Fin n) :
    GeneralLinear.IsInversionRoot (Fin.revPerm : Equiv.Perm (Fin n)) ij ↔ ij.1 < ij.2 := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm := by
      ext x; simp [Equiv.Perm.inv_def]
    rw [hinv]
    simpa [Fin.rev_lt_rev] using h

/-- The inversion roots of the reversal are the strictly upper pairs. -/
def revInversionRootEquiv (n : ℕ) :
    InversionRoot (Fin.revPerm : Equiv.Perm (Fin n)) ≃ UpperEntryPair n :=
  Equiv.subtypeEquivRight fun ij => isInversionRoot_revPerm ij

/-- The coordinate map of the Kazhdan–Patterson integral, as a map into the upper unipotent
group. -/
def revUnipotent (n : ℕ) (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin n)) → ℂ) :
    GeneralLinear.upperUnipotent n ℂ :=
  ⟨((inversionCoordinates (F := ℂ) Fin.revPerm).symm x).val,
    GeneralLinear.inversionUnipotent_le_upperUnipotent _
      ((inversionCoordinates (F := ℂ) Fin.revPerm).symm x).2⟩

theorem revUnipotent_eq (n : ℕ) (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin n)) → ℂ) :
    revUnipotent n x =
      (upperEntryCoordinates (K := ℂ) n).symm
        (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (revInversionRootEquiv n) x) := by
  apply (upperEntryCoordinates (K := ℂ) n).injective
  rw [Homeomorph.apply_symm_apply]
  funext kl
  have h := GeneralLinear.upperEntryCoordinates_inversionCoordinates_symm
    (F := ℂ) (Fin.revPerm : Equiv.Perm (Fin n)) x kl
  rw [revUnipotent, h]
  have hk : GeneralLinear.IsInversionRoot (Fin.revPerm : Equiv.Perm (Fin n)) kl.val :=
    (isInversionRoot_revPerm kl.val).2 kl.2
  rw [GeneralLinear.inversionRootExtension, dite_eq_left hk]
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℂ) (revInversionRootEquiv n) x
    ((revInversionRootEquiv n).symm kl)
  rw [Equiv.apply_symm_apply] at this
  rw [this]
  rfl

theorem measurePreserving_revUnipotent (n : ℕ) :
    MeasurePreserving (revUnipotent n) (kpComplexCoordinateMeasure _)
      (entryHaar complexStandardMeasure n) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℂ) (revInversionRootEquiv n))
      (kpComplexCoordinateMeasure _) (upperEntryProductMeasure complexStandardMeasure n) :=
    measurePreserving_piCongrLeft (fun _ => complexStandardMeasure.measure)
      (revInversionRootEquiv n)
  have h2 : MeasurePreserving (upperEntryCoordinates (K := ℂ) n).symm
      (upperEntryProductMeasure complexStandardMeasure n) (entryHaar complexStandardMeasure n) :=
    ⟨(upperEntryCoordinates (K := ℂ) n).symm.continuous.measurable, rfl⟩
  have h := h2.comp h1
  convert h using 1
  funext x
  exact revUnipotent_eq n x

theorem measurableEmbedding_revUnipotent (n : ℕ) : MeasurableEmbedding (revUnipotent n) := by
  have he : revUnipotent n = ((MeasurableEquiv.piCongrLeft (fun _ => ℂ)
      (revInversionRootEquiv n)).trans
      (upperEntryCoordinates (K := ℂ) n).symm.toMeasurableEquiv) := by
    funext x
    exact revUnipotent_eq n x
  rw [he]
  exact MeasurableEquiv.measurableEmbedding _

theorem sum_adjacent_revUnipotent (r : ℕ)
    (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin (r + 1))) → ℂ) :
    (∑ p : InversionRoot (Fin.revPerm : Equiv.Perm (Fin (r + 1))),
        if (p.1.2 : ℕ) = p.1.1 + 1 then x p else 0) =
      ∑ i : Fin r, ((revUnipotent (r + 1) x).val : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
        i.castSucc i.succ := by
  have hadj (i : Fin r) : GeneralLinear.IsInversionRoot
      (Fin.revPerm : Equiv.Perm (Fin (r + 1))) (i.castSucc, i.succ) :=
    (isInversionRoot_revPerm _).2 Fin.castSucc_lt_succ
  have hentry (i : Fin r) :
      ((revUnipotent (r + 1) x).val : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) i.castSucc i.succ =
        x ⟨(i.castSucc, i.succ), hadj i⟩ := by
    change ((inversionCoordinates (F := ℂ) Fin.revPerm).symm x).val i.castSucc i.succ = _
    rw [GeneralLinear.inversionCoordinates_symm_entry, dite_eq_left (hadj i)]
  simp_rw [hentry]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i _ => ⟨(i.castSucc, i.succ), hadj i⟩) ?_ ?_ ?_ ?_
  · intro i _
    simp
  · intro a _ b _ hab
    have := congrArg (fun p => p.1.1) hab
    simpa using this
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hlt : (p.1.1 : ℕ) < r := by
      have := p.1.2.isLt
      omega
    refine ⟨⟨p.1.1, hlt⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · ext; simp
    · ext; simp [hp]
  · intro i _
    rfl

/-- The Kazhdan–Patterson integrand `ē(∑ᵢ n_{i,i+1}) f(w₀⁻¹ n)` at the coordinates `x` is the
open-cell integrand `f(w₀ n) ψ_{-1}(∑ᵢ n_{i,i+1})` at the matrix `n = revUnipotent (r + 1) x`. -/
theorem kpComplexCoordinateJacquetIntegrand_eq {r : ℕ}
    (f : Langlands.GeneralLinear (r + 1) ℂ → ℂ)
    (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin (r + 1))) → ℂ) :
    kpComplexCoordinateJacquetIntegrand f x =
      f (weylLong (r + 1) ℂ * (revUnipotent (r + 1) x).val * 1) *
        complexWhittakerCharacter (-1) (revUnipotent (r + 1) x).val := by
  have hw : (GeneralLinear.permutation (r + 1) ℂ Fin.revPerm)⁻¹ = weylLong (r + 1) ℂ := by
    rw [← GeneralLinear.weylLong_inv]
    rfl
  have hχ : conj ((complexStandardCharacter
      (∑ p : InversionRoot (Fin.revPerm : Equiv.Perm (Fin (r + 1))),
        if (p.1.2 : ℕ) = p.1.1 + 1 then x p else 0) : Circle) : ℂ) =
      complexWhittakerCharacter (-1) (revUnipotent (r + 1) x).val := by
    unfold complexWhittakerCharacter
    rw [complexScaledCharacter, Langlands.RankinSelberg.UnitaryAdditiveCharacter.scale_neg_one_complex,
      ← sum_adjacent_revUnipotent]
    rfl
  unfold kpComplexCoordinateJacquetIntegrand
  rw [hχ, hw, mul_one, mul_comm]
  rfl

/-- The Kazhdan–Patterson Jacquet integral `∫_N ē(∑ᵢ n_{i,i+1}) f(w₀⁻¹ n) dn` is the open-cell
integral `∫_N f(w₀ n) ψ_{-1}(∑ᵢ n_{i,i+1}) dn` with `ψ_{-1}(x) = e(-x)` and the product of the
measures `|dz ∧ dz̄|` on the entries of `N`. -/
theorem kpComplexCoordinateJacquetIntegral_eq_openCellIntegral {r : ℕ}
    (f : Langlands.GeneralLinear (r + 1) ℂ → ℂ) :
    kpComplexCoordinateJacquetIntegral f =
      openCellIntegral (-1) (entryHaar complexStandardMeasure (r + 1)) f 1 := by
  unfold openCellIntegral kpComplexCoordinateJacquetIntegral
  rw [← (measurePreserving_revUnipotent (r + 1)).integral_comp
    (measurableEmbedding_revUnipotent (r + 1))]
  exact integral_congr_ae (ae_of_all _ (kpComplexCoordinateJacquetIntegrand_eq f))

/-- The Kazhdan–Patterson integrand is integrable exactly when the open-cell integrand is. -/
theorem integrable_kpComplexCoordinateJacquetIntegrand_iff {r : ℕ}
    (f : Langlands.GeneralLinear (r + 1) ℂ → ℂ) :
    Integrable (kpComplexCoordinateJacquetIntegrand f)
        (kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin (r + 1))))) ↔
      Integrable (fun u : GeneralLinear.upperUnipotent (r + 1) ℂ =>
          f (weylLong (r + 1) ℂ * u.val * 1) * complexWhittakerCharacter (-1) u.val)
        (entryHaar complexStandardMeasure (r + 1)) := by
  rw [← (measurePreserving_revUnipotent (r + 1)).integrable_comp_emb
    (measurableEmbedding_revUnipotent (r + 1))]
  exact integrable_congr (ae_of_all _ (kpComplexCoordinateJacquetIntegrand_eq f))

/-! ### Absolute convergence at dominant exponents -/

/-- For a continuous function with the upper-Borel covariance of a phase-power character family
with strictly dominant exponents, the open-cell integrand `u ↦ f(w₀ u) ψ_{-1}(u)` is integrable:
it is dominated by `|f(w₀ u)|`, which is integrable by `integrable_openCell_of_borelCovariance`. -/
theorem integrable_openCellIntegrand_of_borelCovariance {r : ℕ} {χ : ℕ → ℂˣ → ℂ} {e : ℕ → ℂ}
    (hχ : IsPhasePower χ e) (he : IsStrictlyDominant e r)
    {f : Langlands.GeneralLinear (r + 1) ℂ → ℂ} (hf : Continuous f)
    (hcov : ∀ (a : Fin (r + 1) → ℂˣ) (u : GeneralLinear.upperUnipotent (r + 1) ℂ)
      (x : Langlands.GeneralLinear (r + 1) ℂ),
      f (GeneralLinear.Iwasawa.diagonalUnits a * u.val * x) =
        principalSeriesCharacter ℂ (r + 1) χ a * f x) :
    Integrable (fun u : GeneralLinear.upperUnipotent (r + 1) ℂ =>
        f (weylLong (r + 1) ℂ * u.val * 1) * complexWhittakerCharacter (-1) u.val)
      (entryHaar complexStandardMeasure (r + 1)) := by
  have h := ComplexJacquetChamberConvergence.integrable_openCell_of_borelCovariance
    complexStandardMeasure hχ he hf hcov 1
  have hθ : Continuous (fun u : GeneralLinear.upperUnipotent (r + 1) ℂ =>
      complexWhittakerCharacter (-1) u.val) := by
    unfold complexWhittakerCharacter
    exact (complexScaledCharacter (-1)).continuous_complex.comp
      (continuous_finsetSum _ fun i _ =>
        (GeneralLinear.UpperUnipotent.entry i.castSucc i.succ).continuous)
  refine h.norm.mono' (h.aestronglyMeasurable.mul hθ.aestronglyMeasurable)
    (ae_of_all _ fun u => ?_)
  simp [complexWhittakerCharacter]

/-- Under the same hypotheses the Kazhdan–Patterson integrand is integrable for the product of
the measures `|dz ∧ dz̄|`. -/
theorem integrable_kpComplexCoordinateJacquetIntegrand {r : ℕ} {χ : ℕ → ℂˣ → ℂ} {e : ℕ → ℂ}
    (hχ : IsPhasePower χ e) (he : IsStrictlyDominant e r)
    {f : Langlands.GeneralLinear (r + 1) ℂ → ℂ} (hf : Continuous f)
    (hcov : ∀ (a : Fin (r + 1) → ℂˣ) (u : GeneralLinear.upperUnipotent (r + 1) ℂ)
      (x : Langlands.GeneralLinear (r + 1) ℂ),
      f (GeneralLinear.Iwasawa.diagonalUnits a * u.val * x) =
        principalSeriesCharacter ℂ (r + 1) χ a * f x) :
    Integrable (kpComplexCoordinateJacquetIntegrand f)
      (kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin (r + 1))))) :=
  (integrable_kpComplexCoordinateJacquetIntegrand_iff f).mpr
    (integrable_openCellIntegrand_of_borelCovariance hχ he hf hcov)

end Langlands.KazhdanPatterson
