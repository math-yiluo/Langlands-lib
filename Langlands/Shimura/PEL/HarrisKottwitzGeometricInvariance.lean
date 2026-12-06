import Langlands.Shimura.PEL.HarrisKottwitzProductHaar
import Langlands.Shimura.PEL.HarrisKottwitzConjugationGeometry
import Langlands.TraceFormula.RigidOrbitalIntegral
import Langlands.TraceFormula.TwistedOrbitalTermInvariance

/-! # Invariance of the Harris rational orbital sum -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField _root_.Algebra MeasureTheory
open Langlands.Global Langlands.BaseChange Langlands.TraceFormula
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel Langlands.Shimura.KottwitzReal

namespace Langlands.Shimura.KottwitzGlobal.GeometricSide

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Term

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  {σ : AlgebraInvolution ℚ A} {μH : Measure (QuotientPoints σ)}
  {fInf : σ.Points ℝ → ℂ} {φ : σ.FiniteAdelicPoints → ℂ}

/-- The centralizer covolume times the orbital integral at a representative
of the rational geometric side. -/
def term (S : GeometricSide σ μH fInf φ) (i : Fin S.count) : ℂ :=
  ((S.rationalQuotientMeasure i Set.univ).toReal : ℂ) *
    orbitalIntegral (rationalPoint σ (S.rep i)) (S.quotientMeasure i)
      (orbitTest σ fInf φ (S.rep i))

theorem value_eq_sum_term (S : GeometricSide σ μH fInf φ) :
    S.value = ∑ i, S.term i := rfl

private theorem exists_orbitTest_ne_zero (S : GeometricSide σ μH fInf φ)
    {i : Fin S.count} (hi : S.term i ≠ 0) :
    ∃ z : QuotientPoints σ,
      orbitTest σ fInf φ (S.rep i) (z⁻¹ * rationalPoint σ (S.rep i) * z) ≠ 0 := by
  by_contra! h
  apply hi
  rw [term, orbitalIntegral_eq_zero_of_forall _ _ h, mul_zero]

end Term

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

local notation "σ" => D.rationalInvolution

include C in
/-- Two representatives of the same rational conjugacy class give the
same term for any of the compatible measures at fixed ambient measure. -/
theorem term_eq_of_isConj {μH : Measure (QuotientPoints σ)} [μH.IsMulLeftInvariant]
    {fInf : (σ).Points ℝ → ℂ} {φ : (σ).FiniteAdelicPoints → ℂ}
    (S T : GeometricSide σ μH fInf φ)
    {i : Fin S.count} {j : Fin T.count} (hij : IsConj (S.rep i) (T.rep j)) :
    S.term i = T.term j := by
  let : LocallyCompactSpace (QuotientPoints σ) := quotientPoints_locallyCompactSpace D C
  let : PolishSpace (QuotientPoints σ) := quotientPoints_polishSpace D C
  let : DiscreteTopology (rationalSubgroup σ) :=
    SetLike.isDiscrete_iff_discreteTopology.mp (isDiscrete_rationalSubgroup D C)
  obtain ⟨x, hx⟩ := isConj_iff.mp hij
  have hγ : IsTwistedConjugate (rationalSubgroup σ) (MonoidHom.id (QuotientPoints σ))
      (rationalPoint σ (S.rep i)) (rationalPoint σ (T.rep j)) := by
    refine ⟨rationalPoint σ x⁻¹, ⟨x⁻¹, rfl⟩, ?_⟩
    simpa only [map_mul, map_inv, inv_inv, MonoidHom.id_apply] using
      congrArg (rationalPoint σ) hx
  have hscale : scale σ ((σ).diagonalPoints ℝ (T.rep j)) =
      scale σ ((σ).diagonalPoints ℝ (S.rep i)) := by
    rw [← hx, map_mul, map_mul, map_inv]
    simpa only [inv_inv] using
      scale_conj D ((σ).diagonalPoints ℝ x)⁻¹ ((σ).diagonalPoints ℝ (S.rep i))
  have htest : orbitTest σ fInf φ (T.rep j) = orbitTest σ fInf φ (S.rep i) := by
    funext w
    unfold orbitTest
    rw [hscale]
  rw [term, term, htest]
  exact (orbitalTerm_eq_of_isConjugate (rationalSubgroup σ) hγ μH
    (S.centralizerMeasure i) (S.compatible i) (S.rationalCompatible i)
    (T.centralizerMeasure j) (T.compatible j) (T.rationalCompatible j)).2.2 _

include C in
/-- The geometric sum at fixed ambient measure is independent of the chosen
rational representatives and compatible centralizer and quotient measures. -/
theorem value_eq {μH : Measure (QuotientPoints σ)} [μH.IsMulLeftInvariant]
    {fInf : (σ).Points ℝ → ℂ} {φ : (σ).FiniteAdelicPoints → ℂ}
    (S T : GeometricSide σ μH fInf φ) : S.value = T.value := by
  classical
  rw [value_eq_sum_term, value_eq_sum_term]
  have hex (i : Fin S.count) (hi : S.term i ≠ 0) : ∃ j, IsConj (T.rep j) (S.rep i) :=
    T.covers _ (S.exists_orbitTest_ne_zero hi)
  let matchRep (i : Fin S.count) (hi : S.term i ≠ 0) : Fin T.count := (hex i hi).choose
  have hmatch (i : Fin S.count) (hi : S.term i ≠ 0) :
      IsConj (T.rep (matchRep i hi)) (S.rep i) := (hex i hi).choose_spec
  refine Finset.sum_bij_ne_zero (fun i _ hi => matchRep i hi)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ _ h₁ i₂ _ h₂ he
    apply S.distinct
    exact (hmatch i₁ h₁).symm.trans (by rw [he]; exact hmatch i₂ h₂)
  · intro j _ hj
    obtain ⟨i, hij⟩ := S.covers (T.rep j) (T.exists_orbitTest_ne_zero hj)
    have hi : S.term i ≠ 0 := by
      rwa [term_eq_of_isConj D C S T hij]
    exact ⟨i, Finset.mem_univ _, hi, T.distinct _ _ ((hmatch i hi).trans hij)⟩
  · intro i _ hi
    exact term_eq_of_isConj D C S T (hmatch i hi).symm

end Langlands.Shimura.KottwitzGlobal.GeometricSide
