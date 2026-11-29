import Langlands.JacquetLanglands.DivisionDeterminantWindow
import Langlands.BaseChange.TwistedCharacterRegularValues
import Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof
import Langlands.JacquetLanglands.DivisionEllipticOrthogonalityStatement
import Langlands.JacquetLanglands.TransferInputs.CompactCentralCharacterPairing
import Langlands.JacquetLanglands.TransferInputs.DivisionRegularConull
import Langlands.JacquetLanglands.TransferInputs.EllipticNormTransfer
import Langlands.Representation.Smooth.Schur.Proof

/-!
# The elliptic coefficient norm from orthogonality on the division quotient

`EllipticNormReductionStatement` is the implication from `DivisionEllipticOrthogonalityStatement`
(elliptic orthogonality of square-integrable characters of `GL_n(F)`, read on `Dˣ / Z(Dˣ)`) to
`EllipticNormTransferStatement` (the coefficients of an expansion of a square-integrable character
in characters of `Dˣ` have squared norms summing to `1`); `ellipticNormReduction` proves it. The
module also proves that `Dˣ / Z(Dˣ)` is compact (`compactSpace_divisionCentralQuotient`). This is
the orthogonality step of Deligne–Kazhdan–Vignéras, §B.1.f.
-/

noncomputable section

open MeasureTheory TopologicalSpace

namespace Langlands.JacquetLanglands

universe u uV uW

/-- The reduction of the elliptic coefficient norm to transported elliptic orthogonality
(Deligne–Kazhdan–Vignéras §B.1.f): `DivisionEllipticOrthogonalityStatement` implies
`EllipticNormTransferStatement`, at the same field universe `u` and split carrier universe `uV`,
for every carrier universe `uW` of the representations of `Dˣ`. -/
def EllipticNormReductionStatement : Prop :=
  DivisionEllipticOrthogonalityStatement.{u, uV} → EllipticNormTransferStatement.{u, uV, uW}

/-- Orthogonality on the compact central quotient gives the norm of the coefficients of an
elliptic expansion. Scalar translation restricts the nonzero coefficients to the common
unitary central character before applying the compact character pairing. -/
theorem ellipticNormTransfer_of_divisionEllipticOrthogonality
    (horth : DivisionEllipticOrthogonalityStatement.{u, uV}) :
    EllipticNormTransferStatement.{u, uV, uW} := by
  classical
  intro F _ _ _ _ _ D _ _ _ _ _ _ n hn V _ _ π hπ hπirr J _ W _ _ τ hτ hτirr hne a hexp
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  have hfd (j : J) : FiniteDimensional ℂ (W j) :=
    irreducibleDivisionUnitsFiniteDimensional F D (τ j) (hτ j).1 (hτirr j)
  let τs : J → SmoothRep.{0, u, uW} ℂ Dˣ := fun j => SmoothRep.of (τ j) (hτ j).1
  let (j : J) : FiniteDimensional ℂ (τs j) := hfd j
  obtain ⟨μ, hμ⟩ := exists_isHaarMeasure_centralQuotient F n
  obtain ⟨cπ, _⟩ := (hπ μ).2
  choose ω hωlc hω using fun j => (admissibleSchur_centralCharacter (τ j) (hτ j) (hτirr j)).exists
  have htrace (g : GeneralLinear n F) (g' : Dˣ) (h : Corresponds F D g g') :
      HasCharacterValue π hπ.isAdmissible g (∑ j, a j * (τ j).character g') := by
    obtain ⟨c, d, hc, hd, hcd⟩ := hexp g g' h
    have hdtrace (j : J) : d j = (τ j).character g' :=
      (hd j).unique (hasCharacterValue_trace (τ j) (hτ j) g')
    rw [hcd] at hc
    simpa only [hdtrace] using hc
  let I := {j : J // a j ≠ 0}
  let b : I → ℂ := fun i => a i.val
  let : Fintype I := inferInstanceAs (Fintype {j : J // a j ≠ 0})
  have hscalar (i : I) :
      (ω i.val).comp (divisionScalarToCenter F D) = cπ.character.comp GeneralLinear.scalarToCenter :=
    scalarCharacter_eq_of_ne_zero_coefficient F D hn π hπ.isAdmissible cπ τs hτirr hne ω hω
      a htrace i.property
  have hscalar_eq (i : I) (z : Fˣ) :
      ω i.val (divisionScalarToCenter F D z) = cπ.character (GeneralLinear.scalarToCenter z) :=
    DFunLike.congr_fun (hscalar i) z
  let cτ (i : I) : UnitaryCentralCharacter (τ i.val) :=
    { character := ω i.val
      isOpen_ker := (hωlc i.val).isOpen_fiber 1
      norm_eq_one := fun z => by
        obtain ⟨s, rfl⟩ := divisionScalarToCenter_surjective F D z
        rw [hscalar_eq]
        exact cπ.norm_eq_one _
      acts := hω i.val }
  have hcτ (i j : I) : (cτ i).character = (cτ j).character := by
    ext z
    obtain ⟨s, rfl⟩ := divisionScalarToCenter_surjective F D z
    exact congrArg Units.val ((hscalar_eq i s).trans (hscalar_eq j s).symm)
  let Q := Dˣ ⧸ Subgroup.center Dˣ
  let : CompactSpace Q := compactSpace_divisionCentralQuotient F D
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let univCompact : PositiveCompacts Q :=
    { carrier := Set.univ
      isCompact' := isCompact_univ
      interior_nonempty' := by rw [interior_univ]; exact Set.univ_nonempty }
  let ν : Measure Q := Measure.haarMeasure univCompact
  have hν : ν Set.univ = 1 := Measure.haarMeasure_self (K₀ := univCompact)
  let : IsProbabilityMeasure ν := ⟨hν⟩
  choose Θ hΘ using fun g : {g : GeneralLinear n F // IsRegularElliptic g} =>
    BaseChange.ordinaryRegularSemisimpleCharacterValues_charZero F n π hπ.isAdmissible hπirr
      g.val g.property.isRegularSemisimple
  obtain ⟨p, hp, _, _, hpint⟩ :=
    horth F D n hn ν π π hπ hπ hπirr hπirr cπ cπ rfl Θ Θ hΘ hΘ
  have hπint : (∫ x, p x ∂ν) = 1 := by
    simpa only [ite_eq_left (show Nonempty (π.Equiv π) from ⟨Representation.Equiv.refl π⟩),
      hν, ENNReal.toReal_one, Complex.ofReal_one] using hpint
  choose P hP hPint hPval using fun (i j : I) =>
    exists_compactCentralCharacterPairing (τ i.val) (τ j.val) (hτ i.val).1 (hτ j.val).1
      (cτ i) (cτ j) (hcτ i j) ν
  have hΘexp {g : GeneralLinear n F} {g' : Dˣ} (h : Corresponds F D g g') :
      Θ ⟨g, h.1⟩ = ∑ i : I, b i * (τ i.val).character g' := by
    rw [(hΘ ⟨g, h.1⟩).unique (htrace g g' h)]
    change _ = ∑ i : {j : J // a j ≠ 0}, a i.val * (τ i.val).character g'
    symm
    rw [← Finset.subtype_univ]
    exact (Finset.sum_subtype_eq_sum_filter (fun j => a j * (τ j).character g')).trans
      (Finset.sum_filter_of_ne fun j _ hj haz => hj (by simp [haz]))
  obtain ⟨U, _, hU, hUν⟩ := divisionRegularQuotientOpenConull F D
  have hAE : ∀ᵐ x ∂ν, p x = ∑ i : I, ∑ j : I, (star (b i) * b j) * P i j x := by
    filter_upwards [mem_ae_iff.mpr (hUν ν)] with x hx
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g, hg⟩ := exists_corresponds_of_finrank F D hn g' ((hU g').mp hx)
    rw [hp g g' hg, hΘexp hg, mul_comm]
    change (starRingEnd ℂ) (∑ i : I, b i * (τ i.val).character g') *
      (∑ j : I, b j * (τ j.val).character g') = _
    rw [map_sum, Finset.sum_mul]
    simp_rw [map_mul, hP, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [starRingEnd_apply]
    ring
  have hsumIntegrable (i j : I) :
      Integrable (fun x => (star (b i) * b j) * P i j x) ν :=
    (hPint i j).const_mul _
  have (i : I) : (τ i.val).IsIrreducible := hτirr i.val
  have hzero {i j : I} (hij : i ≠ j) :
      Module.finrank ℂ ((τ i.val).IntertwiningMap (τ j.val)) = 0 := by
    have : IsEmpty ((τ i.val).Equiv (τ j.val)) :=
      ⟨fun e => hne (fun he => hij (Subtype.ext he)) ⟨e⟩⟩
    exact Module.finrank_zero_of_subsingleton
  have hnormalization :
      (∫ x, p x ∂ν) = ∑ i : I, ((‖b i‖ ^ 2 : ℝ) : ℂ) := by
    rw [integral_congr_ae hAE, integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hsumIntegrable i j]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum Finset.univ fun j _ => hsumIntegrable i j]
    simp_rw [integral_const_mul, hPval]
    rw [Finset.sum_eq_single i]
    · rw [Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one, mul_one,
        mul_comm]
      simpa only [Complex.ofReal_pow, starRingEnd_apply] using Complex.mul_conj' (b i)
    · intro j _ hj
      rw [hzero hj.symm, Nat.cast_zero, mul_zero]
    · simp
  have hnorm : (∑ i : I, ‖b i‖ ^ 2) = 1 := by
    have hc := hnormalization.symm.trans hπint
    exact_mod_cast hc
  rw [← hnorm]
  change _ = ∑ i : {j : J // a j ≠ 0}, ‖a i.val‖ ^ 2
  symm
  rw [← Finset.subtype_univ]
  exact (Finset.sum_subtype_eq_sum_filter (fun j => ‖a j‖ ^ 2)).trans
    (Finset.sum_filter_of_ne fun j _ hj haz => hj (by simp [haz]))

/-- Proof of `EllipticNormReductionStatement`. -/
theorem ellipticNormReduction : EllipticNormReductionStatement.{u, uV, uW} :=
  ellipticNormTransfer_of_divisionEllipticOrthogonality

end Langlands.JacquetLanglands
