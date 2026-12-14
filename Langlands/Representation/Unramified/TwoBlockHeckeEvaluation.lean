import Langlands.BaseChange.SatakeTwoBlockConstantTerm
import Langlands.BaseChange.SphericalTwoBlockConstantTermExpansion
import Langlands.BaseChange.SatakeCharacter

/-! # Spherical Hecke evaluation on normalized two-block sections -/

noncomputable section

namespace Langlands.Unramified

open MeasureTheory Langlands.Correspondence Langlands.GeneralLinear Langlands.RankinSelberg
open Langlands.RankinSelberg.TwoBlockJacquet Langlands.GodementJacquet.TwoBlock
open Langlands.BaseChange Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private local instance : MeasurableSpace F.Carrier := borel _
private local instance : BorelSpace F.Carrier := ⟨rfl⟩
private local instance : SecondCountableTopology F.Carrier :=
  F.canonicalTopologicalData.secondCountableTopology
private local instance (n : ℕ) : SigmaCompactSpace (GeneralLinear n F.Carrier) :=
  LocalFieldTopology.generalLinear_sigmaCompactSpace F.Carrier n
private local instance (a b : ℕ) :
    SigmaCompactSpace (Matrix (Fin a) (Fin b) F.Carrier) :=
  inferInstanceAs (SigmaCompactSpace (Fin a → Fin b → F.Carrier))

/-- Evaluation at the identity of a spherical Hecke eigenfunction. -/
def HasSphericalHeckeEvaluation (r : ℕ) (s : Eigenvalues (r + 1))
    (b : GeneralLinear (r + 1) F.Carrier → ℂ) : Prop :=
  Continuous b ∧ ∃ ω : SphericalHeckeAlgebra F r →ₐ[ℂ] ℂ, IsSatakeCharacter F r s ω ∧
    ∀ f : SphericalHeckeAlgebra F r, (∫ g, f g * b g ∂sphericalHaar F r) = ω f * b 1

private theorem integrable_test_mul {r : ℕ} (f : SphericalHeckeAlgebra F r)
    {b : GeneralLinear (r + 1) F.Carrier → ℂ} (hb : Continuous b) :
    Integrable (fun g => f g * b g) (sphericalHaar F r) := by
  let f₀ := (Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar F r)
    (sphericalOpenSubgroup F r) (sphericalOpenSubgroup_isCompact F r) f).val
  exact (f₀.continuous.mul hb).integrable_of_hasCompactSupport f₀.hasCompactSupport.mul_right

variable {t : ℕ} {m : Fin 2 → ℕ} (h : ∑ i, (m i + 1) = t + 1)
local notation "B" => succBlockShape m h
local notation "Rect" => Matrix (Fin (m 0 + 1)) (Fin (m 1 + 1)) F.Carrier
local notation:max "H" i:max => GeneralLinear (m i + 1) F.Carrier

private theorem exists_rectangleHaar (K : PadicField.{u} p) (m : Fin 2 → ℕ) :
    ∃ dx : Measure (Matrix (Fin (m 0 + 1)) (Fin (m 1 + 1)) K.Carrier),
      dx.IsAddHaarMeasure ∧ dx {x | ∀ i j, x i j ∈ (ValuativeRel.valuation K.Carrier).integer} = 1 := by
  let T := K.canonicalTopologicalData
  let : T2Space K.Carrier := T.fieldT2
  let : SecondCountableTopology K.Carrier := T.secondCountableTopology
  let O := (ValuativeRel.valuation K.Carrier).integer
  let C : TopologicalSpace.PositiveCompacts K.Carrier :=
    { carrier := O
      isCompact' := T.isCompact_integers
      interior_nonempty' := by
        rw [(Valuation.isOpen_integer (v := ValuativeRel.valuation K.Carrier)).interior_eq]
        exact ⟨0, O.zero_mem⟩ }
  let da := normalizedAdditiveHaar K.Carrier C
  exact ⟨rectangularMeasure da (m 0 + 1) (m 1 + 1), inferInstance,
    rectangularMeasure_entries_one da (m 0 + 1) (m 1 + 1) O Measure.addHaarMeasure_self⟩

/-- A right spherical function has the ambient Hecke evaluation if its
normalized parabolic restriction has the two block evaluations in succession.
Only the second block needs to be tested at all first-block arguments. -/
theorem hasSphericalHeckeEvaluation_twoBlock (z : Fin (t + 1) → ℂˣ)
    (b : GeneralLinear (t + 1) F.Carrier → ℂ) (hb : Continuous b)
    (hk : ∀ g (k : sphericalOpenSubgroup F t), b (g * k.val) = b g)
    (C : H 0 → H 1 → ℂ)
    (hp : ∀ (L : (B).Levi F.Carrier) (x : Rect), b (parabolicPoint h (L, x)) =
      (F.canonicalTopologicalData.leviHalfModulus B L : ℂ) * C (L 0) (L 1))
    (h₀ : HasSphericalHeckeEvaluation F (m 0) (Eigenvalues.ofTuple (fun i => z ((B).index 0 i)))
      (fun a => C a 1))
    (h₁ : ∀ a, HasSphericalHeckeEvaluation F (m 1) (Eigenvalues.ofTuple (fun i => z ((B).index 1 i)))
      (C a)) : HasSphericalHeckeEvaluation F t (Eigenvalues.ofTuple z) b := by
  obtain ⟨ω, hω⟩ := (satakeCharacter p F t).1 (Eigenvalues.ofTuple z)
  obtain ⟨hc₀, ω₀, hω₀, he₀⟩ := h₀
  obtain ⟨ω₁, hω₁, _⟩ := (h₁ 1).2
  refine ⟨hb, ω, hω, fun f => ?_⟩
  obtain ⟨dx, hdx', hdx⟩ := exists_rectangleHaar F m
  obtain ⟨N, α, β, hCT⟩ := exists_twoBlock_sphericalConstantTerm_expansion F h f dx
  have hsat := satakeCharacter_eq_sum_of_twoBlock_constantTerm F h dx hdx f α β hCT
    z ω ω₀ ω₁ hω hω₀ hω₁
  have hI := integrable_integral_parabolicPoint_of_right_sphericalInvariant F h dx hdx
    (integrable_test_mul F f hb) (fun g k => by
      rw [Hecke.HeckeAlgebra.Corner.rightInvariant _ _ _ f k g, hk])
  let μ (i : Fin 2) := generalLinearHaar F.Carrier (m i)
  let g (q : (B).Levi F.Carrier × Rect) := f (parabolicPoint h q) * b (parabolicPoint h q)
  let D (p : H 0 × H 1) := ∑ j, α j p.1 * (β j p.2 * C p.1 p.2)
  have hinner (L : (B).Levi F.Carrier) : (∫ x, g (L, x) ∂dx) = D (L 0, L 1) := by
    dsimp only [g, D]
    simp_rw [hp]
    rw [integral_mul_const, ← mul_assoc, mul_comm (∫ x, f (parabolicPoint h (L, x)) ∂dx),
      hCT L, Finset.sum_mul]
    simp only [mul_assoc]
  have hD : Integrable D ((μ 0).prod (μ 1)) := by
    apply ((measurePreserving_piFinTwo μ).integrable_comp_emb
      (MeasurableEquiv.piFinTwo _).measurableEmbedding).mp
    exact hI.1.integral_prod_left.congr (ae_of_all _ hinner)
  have hsecond (a : H 0) : (∫ d, D (a, d) ∂(μ 1)) =
      ∑ j, ω₁ (β j) * (α j a * C a 1) := by
    obtain ⟨hc₁, χ, hχ, he₁⟩ := h₁ a
    rw [hχ.unique hω₁] at he₁
    dsimp only [D, μ]
    rw [← sphericalHaar_eq_generalLinearHaar F (m 1), integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul, he₁]
      ring
    · exact fun j _ => (integrable_test_mul F (β j) hc₁).const_mul _
  have hb₁ : b 1 = C 1 1 := by
    simpa using hp 1 0
  calc
    _ = ∫ q, g q ∂(parabolicMeasure F h dx) := hI.2.symm
    _ = ∫ L, ∫ x, g (L, x) ∂dx ∂(Measure.pi μ) := integral_prod g hI.1
    _ = ∫ p, D p ∂((μ 0).prod (μ 1)) := by
      rw [← (measurePreserving_piFinTwo μ).integral_comp']
      exact integral_congr_ae (ae_of_all _ hinner)
    _ = ∫ a, ∫ d, D (a, d) ∂(μ 1) ∂(μ 0) := integral_prod D hD
    _ = ω f * b 1 := by
      simp_rw [hsecond]
      dsimp only [μ]
      rw [← sphericalHaar_eq_generalLinearHaar F (m 0), hsat, hb₁, Finset.sum_mul, integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [integral_const_mul, he₀]
        ring
      · exact fun j _ => (integrable_test_mul F (α j) hc₀).const_mul _

end Langlands.Unramified
