import Langlands.BaseChange.EllipticCharacterOrthogonalityStatement
import Langlands.BaseChange.EllipticTraceCentralReduction
import Langlands.BaseChange.EllipticTraceCharacterValues
import Langlands.Representation.Category.UniverseLift

/-! # Finite elliptic trace separation from pairwise orthogonality -/

namespace Langlands.BaseChange

open HarmonicAnalysis JacquetLanglands MeasureTheory
open scoped BigOperators

universe u uI uV uW

private theorem ellipticSquareIntegrableTraceSeparation_of_orthogonality
    (horth : EllipticCharacterOrthogonalityStatement.{u, max uV uW}) :
    EllipticSquareIntegrableTraceSeparationInput.{u, uI, uV, uW} := by
  classical
  intro F _ _ _ _ _ n hn
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let G := GeneralLinear n F
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let Z := Subgroup.center G
  let : MeasurableSpace (G ⧸ Z) := centralQuotientMeasurableSpace F n
  intro μ _ I _ V _ _ W _ _ ρ π hρ hπ hirρ hirπ hsqρ hsqπ cρ cπ hc a htr
  obtain ⟨Θπ, Θρ, hΘπ, hΘρ, hvalues⟩ :=
    exists_ellipticCharacterValues_of_traceSum ρ π hρ hπ hirρ hirπ μ a htr
  obtain ⟨ν, hpair⟩ := horth F n hn
  let σ (i : I) := universeLiftRepresentation.{uW} (ρ i)
  let τ := universeLiftRepresentation.{uV} π
  let eρ (i : I) := universeLiftEquiv.{uW} (ρ i)
  let eπ := universeLiftEquiv.{uV} π
  have hsqσ (i : I) : IsSquareIntegrable (σ i) :=
    (isSquareIntegrable_iff_of_equiv (eρ i)).mp (hsqρ i)
  have hsqτ : IsSquareIntegrable τ := (isSquareIntegrable_iff_of_equiv eπ).mp hsqπ
  have hirσ (i : I) : (σ i).IsIrreducible :=
    (isIrreducible_universeLift_iff.{uW} (ρ i)).mpr (hirρ i)
  have hirτ : τ.IsIrreducible := (isIrreducible_universeLift_iff.{uV} π).mpr hirπ
  have hΘσ (i : I) (g : {g : G // IsRegularElliptic g}) :
      HasCharacterValue (σ i) (hsqσ i).isAdmissible g.val (Θρ i g) :=
    (hasCharacterValue_iff_of_equivariant (ρ i) (hρ i) (σ i) (hsqσ i).isAdmissible
      (eρ i).toLinearEquiv (fun x v => DFunLike.congr_fun ((eρ i).isIntertwining' x) v)
      g.val (Θρ i g)).mp (hΘρ i g)
  have hΘτ (g : {g : G // IsRegularElliptic g}) :
      HasCharacterValue τ hsqτ.isAdmissible g.val (Θπ g) :=
    (hasCharacterValue_iff_of_equivariant π hπ τ hsqτ.isAdmissible
      eπ.toLinearEquiv (fun x v => DFunLike.congr_fun (eπ.isIntertwining' x) v)
      g.val (Θπ g)).mp (hΘπ g)
  let cσ (i : I) := (cρ i).ofEquiv (eρ i)
  let cτ := cπ.ofEquiv eπ
  have hcc (i : I) : (cσ i).character = cτ.character := hc i
  obtain ⟨p, hp, _, hpPair⟩ :=
    hpair τ τ hsqτ hsqτ hirτ hirτ cτ cτ rfl Θπ Θπ hΘτ hΘτ
  choose pρ hpρ hpρInt hpρPair using fun i =>
    hpair (σ i) τ (hsqσ i) hsqτ (hirσ i) hirτ (cσ i) cτ (hcc i) (Θρ i) Θπ (hΘσ i) hΘτ
  have hpEq (q : G ⧸ Z) : p q = ∑ i, a i * pρ i q := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [hp]
      simp_rw [hpρ]
      by_cases hg : IsRegularElliptic g
      · simp only [dite_eq_left hg]
        calc
          _ = (∑ i, a i * Θρ i ⟨g, hg⟩) * star (Θπ ⟨g, hg⟩) :=
            congrArg (fun z => z * star (Θπ ⟨g, hg⟩)) (hvalues ⟨g, hg⟩)
          _ = _ := by simp only [Finset.sum_mul, mul_assoc]
      · simp [hg]
  have hpOne : ∫ q, p q ∂ν = 1 := by
    simpa only [ite_eq_left (show Nonempty (τ.Equiv τ) from ⟨Representation.Equiv.refl τ⟩)]
      using hpPair
  by_contra hnone
  have hzero (i : I) : ∫ q, pρ i q ∂ν = 0 := by
    have hne : ¬ Nonempty ((σ i).Equiv τ) := by
      rintro ⟨e⟩
      exact hnone ⟨i, ⟨eπ.trans (e.symm.trans (eρ i).symm)⟩⟩
    simpa only [ite_eq_right hne] using hpρPair i
  have hz : (∫ q, p q ∂ν) = 0 := by
    simp_rw [hpEq]
    rw [integral_finsetSum _ (fun i _ => (hpρInt i).const_mul (a i))]
    simp_rw [integral_const_mul, hzero, mul_zero, Finset.sum_const_zero]
  exact one_ne_zero (hpOne.symm.trans hz)

/-- Pairwise elliptic character orthogonality implies finite trace separation at all
four independent universes. -/
theorem ellipticDiscreteTraceSeparation_of_orthogonality
    (horth : EllipticCharacterOrthogonalityStatement.{u, max uV uW}) :
    EllipticDiscreteTraceSeparationStatement.{u, uI, uV, uW} :=
  ellipticDiscreteTraceSeparation_of_squareIntegrable
    (ellipticSquareIntegrableTraceSeparation_of_orthogonality horth)

end Langlands.BaseChange
