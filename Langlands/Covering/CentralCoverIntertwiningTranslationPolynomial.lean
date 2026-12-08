import Langlands.Covering.CentralCoverIntertwiningLeviTranslation
import Langlands.Global.IntertwiningDifference.Translation

/-! # Translation polynomials for covering intertwining integrals -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

/-- In the domain of integrability, a translation polynomial for the input gives a
translation polynomial for the covering intertwining integral. The translation point
is moved by Weyl conjugation, and the polynomial variable is divided by the product
of the Haar ratio and the source height character. -/
def CoverIntertwiningTranslationPolynomialStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine V.X.left] [IsAffine M'.X.left]
    [LocallyOfFiniteType M'.X.hom]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (q : Q ⟶ G) (iV : V ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left] (l' : M' ⟶ Q)
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    IsWeylConjugation p l q l' w c →
    LeviSubgroup.IsGeometricUnipotentRadical iU → LeviSubgroup.IsGeometricUnipotentRadical iV →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
    let Ua := parabolicUnipotentImage F p iU
    let Va := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
    ∀ (jU : Ua →* E) (jV : Va →* E), IsUnipotentLift π σ Ua jU → IsUnipotentLift π σ Va jV →
    ∀ (m : AdelicGroupPoints F M') (b : E),
      π b = map F Q G q (map F M' Q l' m) →
    ∃ κ : ℂ, κ ≠ 0 ∧
      ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) (φ : E → ℂ),
        Continuous φ → (∀ n : Ua, ∀ e : E, φ (jU n * e) = φ e) →
      ∀ (D : ℂ[X]),
      let a := (σ (rationalInnerPoint F G w))⁻¹ * b * σ (rationalInnerPoint F G w)
      aeval (leftTranslationEnd a) D φ = 0 →
      ∀ (lam : ComplexCharacterParameter F P),
      let measure := intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w)
      (∀ e, Integrable (intertwiningIntegrand hK π σ iU (iV ≫ q) jV w φ lam e) measure) →
      let x := map F M P l (map F M' M c m)
      aeval (leftTranslationEnd b) (D.comp (C (κ * parameterPower F P lam x)⁻¹ * X))
        (fun e => intertwiningIntegral hK π σ iU (iV ≫ q) jV w φ lam e) = 0

theorem coverIntertwiningTranslationPolynomial :
    CoverIntertwiningTranslationPolynomialStatement.{u, v} := by
  intro F _ _ G P M U Q M' V _ _ _ _ _ _ p _ iU l q iV _ l' w c hw hU hV E _ _ _ π σ hπ hσ
    Ua Va jU jV hjU hjV m b hb
  obtain ⟨κ, hκ, hT⟩ := coverIntertwiningLeviTranslation F G P M U Q M' V p iU l q iV l' w c
    hw hU hV E π σ hπ hσ jU jV hjU hjV m b hb
  refine ⟨κ, hκ, fun K hK φ hφc hφ D => ?_⟩
  intro a hD lam measure hint x
  refine aeval_comp_leftTranslationEnd_eq_zero_of_integral measure b D
    (c := κ * parameterPower F P lam x) (mul_ne_zero hκ (Complex.exp_ne_zero _)) _
    (fun k e => intertwiningIntegrand hK π σ iU (iV ≫ q) jV w (fun y => φ (a ^ k * y)) lam e)
    (fun k e => (hT K hK φ hφc hφ lam k e).1)
    (fun k e => (hT K hK φ hφc hφ lam k e).2.mp (hint _)) ?_
  intro e q'
  let y := (σ (rationalInnerPoint F G w))⁻¹ * jV (Quotient.out q') * e
  have h := congrFun hD y
  rw [aeval_leftTranslationEnd_apply a D (Nat.lt_succ_self _), Pi.zero_apply] at h
  change ∑ k ∈ Finset.range (D.natDegree + 1),
    D.coeff k * (φ (a ^ k * y) * hK.heightPower lam (π y)) = 0
  rw [Finset.sum_congr rfl (fun k _ => (mul_assoc _ _ _).symm), ← Finset.sum_mul, h, zero_mul]

end Langlands.Covering.CentralCover
