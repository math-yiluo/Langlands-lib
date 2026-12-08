import Langlands.Representation.Archimedean.CompactFiniteHolderOrthogonality
import Langlands.Representation.Archimedean.CompactFiniteDerivativeClosure
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Shimura.PEL.HarrisGKDeterminationCompact
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Shimura.PEL.HarrisNormOneCoefficientNonDiscreteVanishingReduction

/-! # Orthogonality to inequivalent tempered representations on the Harris norm-one group -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Topology
open Langlands.Archimedean Langlands.FiniteVectors
open scoped ComplexConjugate ENNReal InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "N" => normOne σ
local notation "K" => harrisCompactFactor D C

private theorem harrisCompactFactor_le_normOne : K ≤ N := by
  intro g hg
  have hg' : multiplier σ g = 1 := hg.2
  change multiplier σ g ^ 2 = 1
  rw [hg', one_pow]

/-- Hölder integrability and vanishing of the product of a subquadratic discrete-series
coefficient with a diagonal coefficient of an inequivalent tempered representation. -/
theorem harrisNormOneTemperedCoefficientOrthogonality :
    HarrisNormOneTemperedCoefficientOrthogonalityStatement.{u,v,w,h} D C := by
  intro χ μ hμ P q hP hPχ hq₁ hq₂ hPq Q hQ hQχ hne v x
  let _ : IsHaarMeasure μ := hμ
  let _ : Module.Finite ℚ A := D.finite_rat
  let _ : SecondCountableTopology N := secondCountableTopology_normOne σ
  let _ : LocallyCompactSpace N := locallyCompactSpace_normOne σ
  let _ : T2Space G := AlgebraInvolution.points_t2Space σ ℝ
  let _ : T2Space N := t2Space_normOne σ
  let _ : IsMulRightInvariant μ := isMulRightInvariant_normOne D C μ
  let _ : IsInvInvariant μ := Langlands.isInvInvariant_of_isMulRightInvariant μ
  have hInv : MeasurePreserving (Inv.inv : N → N) μ μ := measurePreserving_inv μ
  let _ : CompactSpace K := compactSpace_harrisCompactFactor D C
  let _ : MeasurableSpace K := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  have hKN : K ≤ N := harrisCompactFactor_le_normOne D C
  let i := Subgroup.inclusion hKN
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let _ : SecondCountableTopology K :=
    (IsEmbedding.of_comp hi continuous_subtype_val
      (show IsEmbedding (Subtype.val : K → G) from IsEmbedding.subtypeVal)).secondCountableTopology
  let ν := Langlands.Analysis.compactProbabilityHaar K
  let r := q / (q - 1)
  have hr : 2 < r := by
    change 2 < q / (q - 1)
    apply (lt_div_iff₀ (sub_pos.mpr hq₁)).mpr
    linarith
  have hqr : q.HolderConjugate r := (Real.holderConjugate_iff_eq_conjExponent hq₁).mpr rfl
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal q) :=
    hqr.symm.ennrealOfReal
  have hQr := hQ.2 r hr
  let Pq := inverseCoefficientDomain P.action N μ (ENNReal.ofReal q) (v : P.Space)
  let Qr := inverseCoefficientDomain Q.action N μ (ENNReal.ofReal r) (x : Q.Space)
  have hPmem (a : P.Space) (ha : IsFiniteVector (normCompactRepresentation K P.action) a) :
      a ∈ Pq := by
    let f : N → ℂ := fun g => ⟪(v : P.Space), P.action g.val a⟫_ℂ
    change MemLp (f ∘ (Inv.inv : N → N)) (ENNReal.ofReal q) μ
    have hp : MemLp f (ENNReal.ofReal q) μ :=
      hPq v ⟨a, (isFiniteVector_harrisCompactFactor_iff P hPχ a).mp ha⟩
    exact hp.comp_measurePreserving hInv
  have hQmem (a : Q.Space) (ha : IsFiniteVector (normCompactRepresentation K Q.action) a) :
      a ∈ Qr := by
    let f : N → ℂ := fun g => ⟪(x : Q.Space), Q.action g.val a⟫_ℂ
    change MemLp (f ∘ (Inv.inv : N → N)) (ENNReal.ofReal r) μ
    have hq : MemLp f (ENNReal.ofReal r) μ :=
      hQr x ⟨a, (isFiniteVector_harrisCompactFactor_iff Q hQχ a).mp ha⟩
    exact hq.comp_measurePreserving hInv
  have hv := (isFiniteVector_harrisCompactFactor_iff P hPχ (v : P.Space)).mpr v.prop
  have hx := (isFiniteVector_harrisCompactFactor_iff Q hQχ (x : Q.Space)).mpr x.prop
  let β := holderCoefficientPairing Q.action P.action N μ (p := ENNReal.ofReal r)
    (q := ENNReal.ofReal q) (x : Q.Space) (v : P.Space)
  have hdens : Dense {a : P.Space | IsFiniteVector (normCompactRepresentation K P.action) a} :=
    dense_normCompactFinite_of_dense_weights P.action P.continuous_action K ν
      (dense_harrisCompactFactor_finiteWeights D C)
  have hzero : β ⟨x, hQmem x hx⟩ ⟨v, hPmem v hv⟩ = 0 := by
    by_contra hn
    exact hne ((RealRepresentation.isEquivalent_iff_on_normOne hQχ hPχ).mpr
      (equivalent_of_nonzero_holderCoefficientPairing Q.action P.action N μ (x : Q.Space)
        (v : P.Space) K ν hKN Q.continuous_action P.continuous_action hQ.1 hP.1
        (RealRepresentation.isTopologicallyIrreducible_normOne hQχ)
        (RealRepresentation.isTopologicallyIrreducible_normOne hPχ)
        (isAdmissible_harrisCompactFactor Q hQχ) (isAdmissible_harrisCompactFactor P hPχ)
        hQmem hPmem hdens x hx v hv hn))
  have hcoeff (g : N) : conj (restrictedInverseCoefficient Q.action N (x : Q.Space) x g) =
      ⟪(x : Q.Space), Q.action g.val (x : Q.Space)⟫_ℂ := by
    change conj ⟪(x : Q.Space), Q.action g.val⁻¹ (x : Q.Space)⟫_ℂ = _
    rw [inner_conj_symm, ← hQ.1 g (Q.action g.val⁻¹ (x : Q.Space)) (x : Q.Space),
      ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hint := integrable_holderCoefficientProduct Q.action P.action N μ
    (x : Q.Space) (v : P.Space) (hQmem x hx) (hPmem v hv)
  refine ⟨?_, ?_⟩
  · change Integrable (fun g : N => restrictedInverseCoefficient P.action N (v : P.Space) v g *
      ⟪(x : Q.Space), Q.action g.val (x : Q.Space)⟫_ℂ) μ
    simpa only [hcoeff] using hint
  · change (∫ g, restrictedInverseCoefficient P.action N (v : P.Space) v g *
      ⟪(x : Q.Space), Q.action g.val (x : Q.Space)⟫_ℂ ∂μ) = 0
    simpa only [β, holderCoefficientPairing_apply, hcoeff] using hzero

end Langlands.Shimura.KottwitzReal
