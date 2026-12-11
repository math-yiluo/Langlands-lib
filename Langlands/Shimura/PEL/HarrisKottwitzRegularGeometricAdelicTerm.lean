import Langlands.Shimura.PEL.HarrisKottwitzProductHaar
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCountingCovolumeTransport
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularLiftOrbitalComparison

/-! # The geometric term of an ordinary adelic class -/

noncomputable section

open NumberField MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzReal
open Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra E A] [Algebra K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution
local notation "Gℚ" => (σ).similitudes
local notation "Gℝ" => (σ).Points ℝ
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "H" => QuotientPoints σ
local notation "γr" γ:max => (σ).diagonalPoints ℝ γ
local notation "γf" γ:max => (σ).finiteAdelicDiagonal γ
local notation "τ" γ:max => (σ).similitudeCentralizerInvolution γ
local notation "q" γ:max => rationalPoint σ γ

/-- Every compatible counting quotient at a lift has the reference
covolume when its Haar is transported from the reference. -/
theorem regularGeometricCovolume {p : ℕ} [Fact p.Prime] {a : RegularRationalStableClass D}
    (M : RegularStableCentralizerMeasures D a p) {μH : Measure H} {γ : Gℚ}
    (d : RegularGeometricOrbitalData D M μH γ) :
    d.measures.rational Set.univ = M.rational Set.univ := by
  have h := d.measures.rational_compatible
  rw [d.centralizer_eq] at h
  exact (transportedCountingCovolume D d.transport _ _ _ M.rationalCompatible h).symm

/-- The geometric term with Haar transported from the reference torus is
constant on each ordinary adelic class in a regular rational stable class. -/
abbrev RegularGeometricAdelicTermStatement [IsScalarTower E K A] : Prop :=
  ∀ [LocallyCompactSpace H] [PolishSpace H], D.IsDivision →
  ∀ (p : ℕ) [Fact p.Prime] (a : RegularRationalStableClass D)
    (M : RegularStableCentralizerMeasures D a p), IsRegularRational D M.reference →
    ∀ (μH : Measure H) [μH.IsMulLeftInvariant] (f : Gℝ → ℂ) (φ : Gf → ℂ)
      (γ η : Gℚ), IsConj (γr γ) (γr η) → IsConj (γf γ) (γf η) →
      ∀ (d₀ : RegularGeometricOrbitalData D M μH γ) (d₁ : RegularGeometricOrbitalData D M μH η),
        d₀.measures.term (orbitTest σ f φ γ) = d₁.measures.term (orbitTest σ f φ η)

variable [IsScalarTower E K A]

omit [Module.Finite ℚ A] in
private theorem quotientPoint_twistedConj_eq {γ η : Gℚ} (u : normOne σ) (v : Gf)
    (hr : γr η = u.val⁻¹ * γr γ * u.val) (hf : γf η = v⁻¹ * γf γ * v) :
    twistedConj (MonoidHom.id H) (u, v) (q γ) = q η := by
  apply Prod.ext
  · change u⁻¹ * normalized σ (γr γ) * u = normalized σ (γr η)
    rw [hr, normalized_conj D]
  · exact hf.symm

omit [Module.Finite ℚ A] in
private theorem orbitTest_eq_of_realConj {γ η : Gℚ} (u : normOne σ)
    (hr : γr η = u.val⁻¹ * γr γ * u.val) (f : Gℝ → ℂ) (φ : Gf → ℂ) :
    orbitTest σ f φ γ = orbitTest σ f φ η := by
  funext w
  unfold orbitTest
  rw [hr, scale_conj D]

omit [Module.Finite ℚ A] in
/-- If the test is nonzero at some orbit point of one rational lift, it is
nonzero at some orbit point of every lift in the same ordinary adelic class. -/
theorem exists_orbitTest_ne_zero_of_isConjAtRealAndFinite {γ η : Gℚ}
    (hreal : IsConj (γr γ) (γr η)) (hfinite : IsConj (γf γ) (γf η))
    (f : Gℝ → ℂ) (φ : Gf → ℂ)
    (h : ∃ z : H, orbitTest σ f φ γ (z⁻¹ * q γ * z) ≠ 0) :
    ∃ z : H, orbitTest σ f φ η (z⁻¹ * q η * z) ≠ 0 := by
  obtain ⟨u, hr⟩ := exists_normOne_conjugator D hreal
  obtain ⟨v, hv⟩ := isConj_iff.mp hfinite
  let k : H := (u, v⁻¹)
  have hk : k⁻¹ * q γ * k = q η :=
    quotientPoint_twistedConj_eq D u v⁻¹ hr (by simpa only [inv_inv] using hv.symm)
  obtain ⟨z, hz⟩ := h
  refine ⟨k⁻¹ * z, ?_⟩
  rw [← orbitTest_eq_of_realConj D u hr f φ, ← hk]
  have hconj : (k⁻¹ * z)⁻¹ * (k⁻¹ * q γ * k) * (k⁻¹ * z) = z⁻¹ * q γ * z := by group
  rwa [hconj]

omit [Module.Finite ℚ A] [IsScalarTower E K A] in
private theorem adelicEquiv_eq_conj (hD : D.IsDivision)
    {δ γ η : Gℚ} (hδ : IsRegularRational D δ)
    (e₀ : RegularCentralizerTransport D δ γ) (e₁ : RegularCentralizerTransport D δ η)
    (u : normOne σ) (v : Gf) (hr : γr η = u.val⁻¹ * γr γ * u.val)
    (hf : γf η = v⁻¹ * γf γ * v)
    (z : (τ δ).SlicePoints) :
    let k : H := (u, v)
    (RegularCentralizerTransport.adelicEquiv D e₁ z).val =
      k⁻¹ * (RegularCentralizerTransport.adelicEquiv D e₀ z).val * k := by
  dsimp only
  apply Prod.ext
  · apply Subtype.ext
    change ((σ).similitudeCentralizerPointsEquiv η ℝ (e₁.pointsContinuousEquiv ℝ z.1.val)).val =
      u.val⁻¹ *
        ((σ).similitudeCentralizerPointsEquiv γ ℝ (e₀.pointsContinuousEquiv ℝ z.1.val)).val * u.val
    exact regularLiftCentralizer_eq_conj hD hδ e₀ e₁ u.val⁻¹
      (by simpa only [inv_inv] using hr.symm) z.1.val |>.trans (by rw [inv_inv])
  · let Af := FiniteAdeles ℚ
    change ((σ).similitudeCentralizerPointsEquiv η Af (e₁.pointsContinuousEquiv Af z.2)).val =
      v⁻¹ *
        ((σ).similitudeCentralizerPointsEquiv γ Af (e₀.pointsContinuousEquiv Af z.2)).val * v
    exact regularLiftCentralizer_eq_conj hD hδ e₀ e₁ v⁻¹
      (by
        rw [inv_inv]
        change v⁻¹ * γf γ * v = γf η
        exact hf.symm) z.2 |>.trans (by rw [inv_inv])

set_option maxHeartbeats 1400000 in
theorem regularGeometricAdelicTerm : RegularGeometricAdelicTermStatement D := by
  intro _ _ hD p _ a M hM μH _ f φ γ η hreal hfinite d₀ d₁
  obtain ⟨u, hr⟩ := exists_normOne_conjugator D hreal
  obtain ⟨v, hv⟩ := isConj_iff.mp hfinite
  let k : H := (u, v⁻¹)
  have hf : γf η = v⁻¹⁻¹ * γf γ * v⁻¹ := by simpa only [inv_inv] using hv.symm
  have hk : twistedConj (MonoidHom.id H) k (q γ) = q η :=
    quotientPoint_twistedConj_eq D u v⁻¹ hr hf
  let e := centralizerConjOfEq k (q γ) (q η) hk
  let eQ := centralizerQuotientConjOfEq k (q γ) (q η) hk
  have he : (d₁.transport.adelicEquiv : _ → _) = e ∘ d₀.transport.adelicEquiv := by
    funext z
    apply Subtype.ext
    change (RegularCentralizerTransport.adelicEquiv D d₁.transport z).val =
      (centralizerConjOfEq k (q γ) (q η) hk
        (RegularCentralizerTransport.adelicEquiv D d₀.transport z)).val
    rw [centralizerConjOfEq_val]
    exact adelicEquiv_eq_conj D hD hM d₀.transport d₁.transport u v⁻¹ hr hf z
  have hμ : d₁.measures.centralizer = d₀.measures.centralizer.map e := by
    rw [d₀.centralizer_eq, d₁.centralizer_eq, he]
    have heM : Measurable (e : _ → _) := e.continuous.measurable
    have htransportM : Measurable (d₀.transport.adelicEquiv : _ → _) :=
      d₀.transport.adelicEquiv.continuous.measurable
    exact (Measure.map_map heM htransportM).symm
  let : d₀.measures.centralizer.IsMulRightInvariant := d₀.measures.rightInvariant
  let : d₁.measures.centralizer.IsMulRightInvariant := d₁.measures.rightInvariant
  let : IsFiniteMeasureOnCompacts d₁.measures.centralizer := d₁.measures.finiteOnCompacts
  let : d₁.measures.centralizer.IsOpenPosMeasure := d₁.measures.openPos
  have hcompat (m : Measure (centralizer σ η)) [m.IsMulRightInvariant]
      (hm : m = d₀.measures.centralizer.map e) : IsCompatible (centralizer σ η) μH m
      (d₀.measures.orbital.map eQ) := by
    subst m
    exact isCompatible_centralizerQuotientConjOfEq k (q γ) (q η) hk μH
      _ _ d₀.measures.orbital_compatible
  have hquot := d₁.measures.orbital_compatible.unique (isClosed_twistedCentralizer_id _)
    (hcompat _ hμ)
  have horb : orbitalIntegral (q η) d₁.measures.orbital (orbitTest σ f φ γ) =
      orbitalIntegral (q γ) d₀.measures.orbital (orbitTest σ f φ γ) := by
    rw [hquot]
    exact orbitalIntegral_centralizerQuotientConjOfEq k (q γ) (q η) hk _ _
  change ((d₀.measures.rational Set.univ).toReal : ℂ) * orbitalIntegral
      (q γ) d₀.measures.orbital (orbitTest σ f φ γ) =
    ((d₁.measures.rational Set.univ).toReal : ℂ) * orbitalIntegral
      (q η) d₁.measures.orbital (orbitTest σ f φ η)
  rw [regularGeometricCovolume D M d₀, regularGeometricCovolume D M d₁,
    ← orbitTest_eq_of_realConj D u hr f φ, horb]

end Langlands.Shimura.KottwitzGlobal
