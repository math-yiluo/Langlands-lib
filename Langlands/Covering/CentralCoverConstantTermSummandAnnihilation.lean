import Langlands.Covering.CentralCoverIntertwiningRadicalInvariance
import Langlands.Covering.CentralCoverIntertwiningTranslationPolynomial
import Langlands.Global.IntertwiningDifference.TermAnnihilation

/-! # Annihilating polynomials for covering constant-term summands -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

/-- In the domain of absolute convergence, an untwisted translation polynomial
for an inducing function yields an annihilating polynomial for the corresponding
covering constant-term summand. Its roots are rescaled by the Haar ratio, source
height character and the eigenvalue of the external twist. -/
def CoverConstantTermSummandAnnihilationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G Q M' V P₁ M₁ U₁ Q₁ M₁' V₁ : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P₁.X.left]
    [IsAffine V.X.left] [IsAffine V₁.X.left] [IsAffine M₁'.X.left]
    [LocallyOfFiniteType M₁'.X.hom]
    (q : Q ⟶ G) (l' : M' ⟶ Q) (iV : V ⟶ Q),
    IsIso (subgroupMultiplication l' iV) → LeviSubgroup.IsGeometricUnipotentRadical iV →
    ∀ (p₁ : P₁ ⟶ G) [IsClosedImmersion p₁.hom.hom.left] (iU₁ : U₁ ⟶ P₁) (l₁ : M₁ ⟶ P₁)
      (q₁ : Q₁ ⟶ G) (iV₁ : V₁ ⟶ Q₁) [IsClosedImmersion (iV₁ ≫ q₁).hom.hom.left]
      (l₁' : M₁' ⟶ Q₁) (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M₁' ⟶ M₁),
    IsWeylConjugation p₁ l₁ q₁ l₁' w c →
    LeviSubgroup.IsGeometricUnipotentRadical iU₁ → LeviSubgroup.IsGeometricUnipotentRadical iV₁ →
    let Va := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
    let Va₁ := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV₁ ≫ q₁))
    let Ua₁ := parabolicUnipotentImage F p₁ iU₁
    Va ≤ Va₁ →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
    ∀ (jU₁ : Ua₁ →* E) (jV₁ : Va₁ →* E), IsUnipotentLift π σ Ua₁ jU₁ → IsUnipotentLift π σ Va₁ jV₁ →
    ∀ (m : AdelicGroupPoints F M₁') (m₀ : AdelicGroupPoints F M') (b : E),
      π b = map F Q₁ G q₁ (map F M₁' Q₁ l₁' m) →
      π b = map F Q G q (map F M' Q l' m₀) →
      (∀ y : rationalImage F (l' ≫ q), Commute (rationalImageLift (l' ≫ q) σ y) b) →
    ∃ κ : ℂ, κ ≠ 0 ∧
      ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p₁ K) (ψ : E → ℂ),
        Continuous ψ → (∀ n : Ua₁, ∀ e : E, ψ (jU₁ n * e) = ψ e) →
      ∀ (D : ℂ[X]), D ≠ 0 →
      let a := (σ (rationalInnerPoint F G w))⁻¹ * b * σ (rationalInnerPoint F G w)
      aeval (leftTranslationEnd a) D ψ = 0 →
      ∀ (lam : ComplexCharacterParameter F P₁) (χ : E → ℂ) (h : ℂ),
        h ≠ 0 → (∀ (k : ℕ) e, χ (b ^ k * e) = h ^ k * χ e) →
      let measure := intertwiningMeasure F p₁ iU₁ (iV₁ ≫ q₁) (innerAdelicPoint F G w)
      (∀ e, Integrable (intertwiningIntegrand hK π σ iU₁ (iV₁ ≫ q₁) jV₁ w ψ lam e) measure) →
      let I := fun e => intertwiningIntegral hK π σ iU₁ (iV₁ ≫ q₁) jV₁ w ψ lam e
      let reps := fun d : RelativeRationalCosets F q₁ q => rationalImageLift q σ (Quotient.out d)
      (∀ e, Summable fun d => I (reps d * e)) →
      let x := map F M₁ P₁ l₁ (map F M₁' M₁ c m)
      aeval (leftTranslationEnd b)
          (D.roots.map fun r => X - C (κ * parameterPower F P₁ lam x * h * r)).prod
          (fun e => χ e * ∑' d, I (reps d * e)) = 0

theorem coverConstantTermSummandAnnihilation : CoverConstantTermSummandAnnihilationStatement.{u, v} := by
  intro F _ _ G Q M' V P₁ M₁ U₁ Q₁ M₁' V₁ _ _ _ _ _ _ _ q l' iV hmulQ hV
    p₁ _ iU₁ l₁ q₁ iV₁ _ l₁' w c hw hU₁ hV₁ Va Va₁ Ua₁ hVV E _ _ _ π σ hπ hσ
    jU₁ jV₁ hjU₁ hjV₁ m m₀ b hb₁ hb hcent
  obtain ⟨κ, hκ, hT⟩ := coverIntertwiningTranslationPolynomial F G P₁ M₁ U₁ Q₁ M₁' V₁
    p₁ iU₁ l₁ q₁ iV₁ l₁' w c hw hU₁ hV₁ E π σ hπ hσ jU₁ jV₁ hjU₁ hjV₁ m b hb₁
  refine ⟨κ, hκ, fun K hK ψ hψc hψ D hD0 => ?_⟩
  intro a hD lam χ h hh hχ measure hint I reps hsum x
  have hIzero := hT K hK ψ hψc hψ D hD lam hint
  let jV := jV₁.comp (Subgroup.inclusion hVV)
  let Vsub := jV.range
  have hjV (n : Va) : π (jV n) = n.val := hjV₁.lift (Subgroup.inclusion hVV n)
  have hIinv : ∀ z ∈ Vsub, ∀ e, I (z * e) = I e := by
    rintro z ⟨n, rfl⟩ e
    exact (coverIntertwiningRadicalInvariance F G P₁ U₁ V₁ p₁ iU₁ (iV₁ ≫ q₁) w hU₁
      hV₁.1.smooth hV₁.1.connectedSpace hV₁.1.isUnipotent E π σ hπ hσ
      jU₁ jV₁ hjU₁ hjV₁ K hK ψ hψ lam (Subgroup.inclusion hVV n) e).1
  have hnorm (g : E) (gQ : AdelicGroupPoints F Q) (hgQ : π g = map F Q G q gQ) :
      ∀ z ∈ Vsub, g * z * g⁻¹ ∈ Vsub := by
    have hc (z : (map F V G (iV ≫ q)).toMonoidHom.range) :
        (MulAut.conj (π g)).toMonoidHom z.val ∈ Va := by
      change π g * z.val * (π g)⁻¹ ∈ Va
      rw [hgQ]
      exact conj_mem_adelicPoints_range q iV hV.1.isNormal gQ z.property
    rintro z ⟨y, rfl⟩
    let : Smooth V.X.hom := hV.1.smooth
    have hy := coverUnipotentConjugation F G V (iV ≫ q) hV.1.isUnipotent inferInstance
      E π hπ Va jV jV hjV hjV g hc y
    exact ⟨_, hy.symm⟩
  have hcomm (d : RelativeRationalCosets F q₁ q) (k : ℕ) (e : E) :
      I (reps d * b ^ k * e) = I (b ^ k * reps d * e) := by
    let dQ : rationalImage F q := Quotient.out d
    obtain ⟨_, ⟨y, rfl⟩, v, hv, hdecomp⟩ :=
      exists_rationalImage_levi_mul_radical l' iV hmulQ dQ.property
    let yA := map F M' G (l' ≫ q) (rational F M' y)
    let yM : rationalImage F (l' ≫ q) := ⟨yA, ⟨y, rfl⟩⟩
    let yF : rationalSubgroup F G := ⟨yA, rationalImage_le_rationalSubgroup (l' ≫ q) yM.property⟩
    let vF : rationalSubgroup F G := ⟨v, rationalImage_le_rationalSubgroup (iV ≫ q) hv⟩
    have hvA : v ∈ Va := by
      obtain ⟨z, rfl⟩ := hv
      exact ⟨rational F V z, rfl⟩
    let vA : Va := ⟨v, hvA⟩
    have hvLift : σ vF = jV vA := (hjV₁.rational (Subgroup.inclusion hVV vA) vF.property).symm
    have hRep : reps d = σ yF * jV vA := by
      change σ (⟨dQ.val, rationalImage_le_rationalSubgroup q dQ.property⟩ : rationalSubgroup F G) = _
      rw [show (⟨dQ.val, rationalImage_le_rationalSubgroup q dQ.property⟩ : rationalSubgroup F G) =
        yF * vF from Subtype.ext hdecomp, map_mul, hvLift]
    have hyNorm : π (σ yF) = map F Q G q (map F M' Q l' (rational F M' y)) := by
      rw [hσ yF]
      exact map_comp_apply_of_hom l' _
    rw [hRep]
    exact apply_mul_pow_mul_eq_of_leftInvariant hIinv (show jV vA ∈ Vsub from ⟨vA, rfl⟩)
      (hnorm _ _ hyNorm) (hnorm _ _ hb) (hcent yM).eq k e
  have hterm := aeval_leftTranslationEnd_tsum_eq_zero b _ hIzero reps hcomm hsum
  have htw := aeval_comp_leftTranslationEnd_mul_eq_zero b D hh hχ hterm
  have hι : κ * parameterPower F P₁ lam x * h ≠ 0 :=
    mul_ne_zero (mul_ne_zero hκ (Complex.exp_ne_zero _)) hh
  simpa only [mul_assoc] using aeval_prod_roots_eq_zero_of_comp b hD0 hι htw

end Langlands.Covering.CentralCover
