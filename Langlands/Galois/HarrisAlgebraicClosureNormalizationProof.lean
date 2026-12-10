import Langlands.Galois.GaloisCoefficientExtensionProof
import Langlands.Galois.HarrisAlgebraicClosureNormalizationStatement
import Langlands.Galois.HarrisMiddleDegreeNormalizationReductionProof

/-! # Arithmetic normalization over the algebraic closure -/

noncomputable section

universe uV uW uA

namespace Langlands.GaloisRepresentation

open Polynomial Langlands.Global Langlands.Unramified
open MiddleDegreeNormalization

/-- Twisting by the inverse of the transported Hecke avatar gives Clozel's arithmetic
normalization over `ℚ̄_ℓ`. -/
theorem harrisAlgebraicClosureNormalization :
    HarrisAlgebraicClosureNormalizationStatement.{uV, uW, uA} := by
  intro E _ _ _ _ r c s hs K _ _ j μ hμ ℓ _ ιℓ a W _ hW
  obtain ⟨B, -, hB⟩ :=
    galoisCoefficientExtension.{0, 0, 0, uA, uV} E (PadicAlgCl ℓ) (PadicAlgCl ℓ)
      (RingHom.id _) continuous_id W
  obtain ⟨lam, f, -, -, hcompat⟩ :=
    exists_compatibleCoefficientCompletionEmbedding ℓ ιℓ.symm j
  have hfj (x : K) : f (NumberField.FinitePlace.embedding lam x) = ιℓ (j x) :=
    (RingEquiv.symm_apply_eq ιℓ).mp (hcompat x)
  have hcomp : f.comp (algebraMap K (FiniteCompletion K lam)) = ιℓ.toRingHom.comp j :=
    RingHom.ext hfj
  obtain ⟨L', hL', hnum, ι', S, av, ψ, hav⟩ := algebraicHeckeCharacterAvatar.{0, 0} E μ hμ
  obtain ⟨lam', f', hlam', hf', hι'⟩ :=
    exists_compatibleCoefficientCompletionEmbedding ℓ ιℓ.symm ι'
  let χ := transportedInverse f' (ψ lam')
  have hχ : Continuous fun g => (χ g : PadicAlgCl ℓ) :=
    continuous_transportedInverse f' hf' (ψ lam')
  let R := twist χ hχ B
  have hgood : ∀ᶠ w : FinitePlace E in Filter.cofinite, ∀ hw : w ∉ s.exceptional,
      HasEulerPolynomialAt R w
        ((clozelEulerPolynomial (s.eigenvalues w hw) 1 (residueCardinality w) ^ a).map
          ιℓ.toRingHom) := by
    have hℓ : ∀ᶠ w : FinitePlace E in Filter.cofinite, residueCharacteristic w ≠ ℓ :=
      (finite_setOf_residueCharacteristic_eq E (Fact.out : ℓ.Prime).ne_zero).eventually_cofinite_notMem
    filter_upwards [hW, S.eventually_cofinite_notMem, hℓ] with w hWw hSw hℓw hw
    obtain ⟨P, hroots, hWP⟩ := hWw hw
    obtain ⟨⟨π, hπ, hμπ⟩, hcoeff⟩ := hav.2 w hSw
    obtain ⟨hψur, hψF⟩ := hcoeff lam' (by rwa [hlam'])
    have hBP : HasEulerPolynomialAt B w
        ((((P ^ a).map (algebraMap K (FiniteCompletion K lam))).reverse).map f) := by
      rw [← reverse_map, Polynomial.map_map, hcomp]
      simpa only [Polynomial.map_id] using hB w _ hWP
    rw [clozelEulerPolynomial_eq]
    refine hasEulerPolynomialAt_twist j ιℓ f hfj a B χ hχ
      (Units.ne_zero (μ.finiteComponent w π)) ?_ ?_ _ _ P
      (by simpa only [Multiset.bind_def, Multiset.pure_def, Multiset.bind_singleton,
        Multiset.map_map, Function.comp_def] using hroots π hπ) hBP
    · intro i
      have hi : ψ lam' (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding w)
          i.val) = 1 := hψur i
      apply Units.ext
      rw [transportedInverse_apply, hi, Units.val_one, map_one, inv_one, Units.val_one]
    · intro g hg
      have hv : (ψ lam' (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding w) g) :
          FiniteCompletion L' lam') = NumberField.FinitePlace.embedding lam' (av w : L') :=
        hψF g hg
      have hfe : f' (NumberField.FinitePlace.embedding lam' (av w : L')) = ιℓ (ι' (av w)) :=
        (RingEquiv.symm_apply_eq ιℓ).mp (hι' _)
      rw [transportedInverse_apply, hv, hfe, hμπ]
  refine ⟨R, ?_, s, hs, hgood⟩
  have : Infinite (FinitePlace E) := numberField_finitePlaces_infinite E
  obtain ⟨w, hw1, hw2⟩ := (hgood.and s.exceptional.eventually_cofinite_notMem).exists
  obtain ⟨-, g, -, hPg⟩ := hw1 hw2
  have hdeg := eulerPolynomial_natDegree (atFinitePlace w R) g
  rw [hPg, natDegree_map_clozelEulerPolynomial_pow _ (residueCardinality_ne_zero w)] at hdeg
  exact hdeg.symm

end Langlands.GaloisRepresentation
