import Langlands.BaseChange.Unitary.SimilitudeNormalizedMeasures
import Langlands.BaseChange.RegularOrbitalProfilesFromCharts
import Langlands.TraceFormula.SingleOrbitGeometricTrace

/-! # Prescribing normalized orbital values on fixed-centralizer sections -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Topology
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped NNReal

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {θ : X →* X} {μ : Measure X}
  {m : SimilitudeLocalOrbitalMeasures θ μ}

/-- Conjugacy invariance on the locus of centralizers with largest compact open subgroup. -/
theorem SimilitudeLocalOrbitalMeasures.Normalized.value_conj (hm : m.Normalized)
    (hθ : Continuous θ) {x y : X} (hx : HasLargestCompactOpenSubgroup (twistedCentralizer θ x))
    (hxy : IsTwistedConjugate ⊤ θ x y) (f : X → ℂ) : m.value f y = m.value f x := by
  obtain ⟨a, -, rfl⟩ := hxy
  let R : Set X := {z | HasLargestCompactOpenSubgroup (twistedCentralizer θ z)}
  let q : RegularOrbitalMeasures θ μ R :=
    { centralizer := fun z => m.centralizer z.val
      quotient := fun z => m.quotient z.val
      haar := fun z => m.centralizerHaar z.val
      rightInvariant := fun z => m.centralizerRightInvariant z.val
      compatible := fun z => m.compatible z.val }
  have hq : q.IsNormalized := fun z => ⟨z.property, hm z.val z.property⟩
  have hy : twistedConj θ a x ∈ R := by
    let e := (twistedCentralizerConj θ x a).symm
    exact hx.of_isClosedEmbedding e.toMonoidHom e.toHomeomorph.isClosedEmbedding
  let : μ.IsHaarMeasure := m.haar
  exact (hq.orbitalConj hθ ⟨x, hx⟩ a hy f).2

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
/-- Vanishing on a full orbit gives zero orbital value. -/
theorem SimilitudeLocalOrbitalMeasures.value_zero (m : SimilitudeLocalOrbitalMeasures θ μ)
    (f : X → ℂ) (x : X) (hf : ∀ a, f (twistedConj θ a x) = 0) : m.value f x = 0 := by
  have hz : twistedOrbitFunction θ x f = 0 := by
    funext q
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    exact hf a
  rw [value, twistedOrbitalIntegral, hz]
  exact integral_zero _ _

omit [SecondCountableTopology X] in
private theorem integral_of_sameCentralizer (hm : m.Normalized) (hθ : Continuous θ)
    {H : Subgroup X} (h : HasLargestCompactOpenSubgroup H)
    [h.haar.IsMulRightInvariant] (ν : Measure (LeftQuotient H))
    (hν : IsCompatible H μ h.haar ν) {x : X} (hx : twistedCentralizer θ x = H)
    (f : X → ℂ) (φ : LeftQuotient H → ℂ)
    (hf : ∀ a, f (twistedConj θ a x) = φ (leftQuotientMap H a)) :
    m.value f x = ∫ q, φ q ∂ν := by
  subst H
  let : (m.centralizer x).IsMulRightInvariant := m.centralizerRightInvariant x
  have hμ : m.centralizer x = (1 : ℝ≥0) • h.haar := by rw [one_smul, hm x h]
  have he : ν = m.quotient x := by
    simpa only [one_smul] using hν.eq_smul_of_subgroup_smul
      (isClosed_twistedCentralizer θ hθ x) (m.compatible x) hμ
  have hφ : twistedOrbitFunction θ x f = φ := by
    funext q
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    exact hf a
  rw [SimilitudeLocalOrbitalMeasures.value, twistedOrbitalIntegral, hφ, he]

omit [SecondCountableTopology X] in
/-- A fixed compact open set of conjugators admits one weight giving the desired
orbital value along an entire section with constant centralizer. -/
theorem exists_similitudeOrbitalWeight (hm : m.Normalized) (hθ : Continuous θ)
    {b : X} (h : HasLargestCompactOpenSubgroup (twistedCentralizer θ b))
    {K : Set X} (hc : IsCompact K) (ho : IsOpen K) (hne : K.Nonempty) (z : ℂ) :
    ∃ w : ℂ, ∀ x : X, twistedCentralizer θ x = twistedCentralizer θ b →
      ∀ f : X → ℂ, (∀ a, f (twistedConj θ a x) =
        (leftQuotientMap (twistedCentralizer θ b) '' K).indicator
          (fun _ => w) (leftQuotientMap (twistedCentralizer θ b) a)) → m.value f x = z := by
  let H := twistedCentralizer θ b
  let ν := m.quotient b
  let C := leftQuotientMap H '' K
  have hc' : IsCompact C := hc.image (leftQuotient_isOpenQuotientMap H).continuous
  have ho' : IsOpen C := (leftQuotient_isOpenQuotientMap H).isOpenMap _ ho
  have compatible_of_eq (η : Measure H) (hη : m.centralizer b = η) :
      let _ : η.IsMulRightInvariant := hη ▸ m.centralizerRightInvariant b
      IsCompatible H μ η ν := by
    subst η
    exact m.compatible b
  let : h.haar.IsMulRightInvariant := (hm b h) ▸ m.centralizerRightInvariant b
  have hν : IsCompatible H μ h.haar ν := compatible_of_eq _ (hm b h)
  obtain ⟨hpos, hfin⟩ := hν.measure_pos_lt_top hc' ho' (hne.image _)
  have hn : (ν.real C : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  refine ⟨z / ν.real C, fun x hx f hf => ?_⟩
  rw [integral_of_sameCentralizer hm hθ h ν hν hx f
    (C.indicator (fun _ => z / ν.real C)) hf, integral_indicator ho'.measurableSet,
    setIntegral_const, Complex.real_smul, mul_div_cancel₀ _ hn]

end Langlands.BaseChange.Unitary
