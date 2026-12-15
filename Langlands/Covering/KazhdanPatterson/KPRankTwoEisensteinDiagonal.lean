import Langlands.Covering.KazhdanPatterson.KPRankTwoInducingBasis
import Langlands.Covering.KazhdanPatterson.KPRankTwoEisensteinCoefficient
import Langlands.Covering.KazhdanPatterson.KPRankTwoLinePlancherel
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Global.AdelicEisensteinImaginaryHolomorphyProof
import Langlands.Global.AdelicEisensteinConvergenceProof

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration

local notation "X₁" => (Fin 1 → ℝ)
local notation "σ" => spectralMeasure 1
local notation "ω" => (((Fintype.card Bool : ℝ≥0∞)⁻¹) • spectralMeasure 1)

/-- The product of two row coefficients with the common scale removed. -/
def scaledPair {J : Type*} (κ : ℝ) (u v : J → X₁ → ℂ) (x : X₁) (j : J) : ℂ :=
  u j x * conj (v j x) / (κ : ℂ) ^ 2

private theorem scaledPair_spec {J E : Type*} [Countable J] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis J ℂ E) {κ : ℝ} (hk : 0 < κ)
    {ν : Measure X₁} (hν : ν = ω) (A B : Lp E 2 ν) (u v : J → X₁ → ℂ)
    (hu : ∀ j, ∀ᵐ x ∂σ, (κ : ℂ) * inner ℂ (A x) (b j) = u j x)
    (hv : ∀ j, ∀ᵐ x ∂σ, (κ : ℂ) * inner ℂ (B x) (b j) = v j x) :
    (∀ᵐ x ∂σ, Summable (scaledPair κ u v x)) ∧
    Integrable (fun x => ∑' j, scaledPair κ u v x j) ω ∧
    (∫ x, inner ℂ (A x) (B x) ∂ω) = ∫ x, ∑' j, scaledPair κ u v x j ∂ω := by
  subst ν
  have h : ∀ᵐ x ∂σ, HasSum (scaledPair κ u v x) (inner ℂ (A x) (B x)) := by
    filter_upwards [ae_all_iff.mpr hu, ae_all_iff.mpr hv] with x hx hy
    refine (b.hasSum_inner_mul_inner (A x) (B x)).congr_fun fun j => ?_
    unfold scaledPair
    rw [← hx j, ← hy j, map_mul, Complex.conj_ofReal, inner_conj_symm]
    have hne : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    field_simp
  have he : (fun x => ∑' j, scaledPair κ u v x j) =ᵐ[ω] fun x => inner ℂ (A x) (B x) :=
    Measure.smul_absolutelyContinuous.ae_le (h.mono fun _ hx => hx.tsum_eq)
  exact ⟨h.mono fun _ hx => hx.summable, (L2.integrable_inner (𝕜 := ℂ) A B).congr he.symm,
    integral_congr_ae he.symm⟩

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  [IsAffine U.X.left] {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  [IsClosedImmersion (iU ≫ p).hom.hom.left] {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  (hG : IsConnectedReductive G) {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)

local notation "H" => AdelicGroupPoints F G
local notation "Y" => CanonicalQuotient F G
local notation "dY" => canonicalMeasure F G
local notation "Λ" => ComplexCharacterParameter F P
local notation "Disc" => discreteSpectrum F G hG
local notation "nP" => (fun _ : Unit => ∑ _ : Unit, Fintype.card Bool)
attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace

/-- Expansion in a countable Hilbert basis of actual inducing forms. -/
def LineExpansion : Prop :=
  ∃ μM : Measure (AdelicGroupPoints F M), μM.IsHaarMeasure ∧
    IsIwasawaCompatibleMeasure K hK.isCompact p iU l μM ∧
  ∃ (n : ℕ) (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (β : (Fin n → ℝ) → ℝ),
    (Continuous β ∧ HasCompactSupport β ∧ (∀ y, 0 ≤ β y) ∧ ∫ y, β y = 1) ∧
  ∃ (κ : ℝ), 0 < κ ∧
  ∃ (s : Set ℕ) (b : HilbertBasis s ℂ (inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β))
    (v : s → H → ℂ) (E : s → Λ → H → ℂ),
    (∀ j, IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l (v j) ∧
      ⇑(b j : Lp ℂ 2 (inducedL2Measure K hK.isCompact l μM e β)) =ᵐ[inducedL2Measure K hK.isCompact l μM e β]
        inducedRestriction K p l (v j)) ∧
    (∀ j, ∃ D : Set Λ, Set.range (imaginaryParameter F P) ⊆ D ∧
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E j lam g) D) ∧
      ∃ c : ℝ, ∀ lam, r.IsRegularParameter hA hT c lam → E j lam = hK.eisensteinSeries (v j) lam) ∧
    ∀ f g : C_c(H, ℂ),
      let q := fun y : Y => scaledPair κ (fun j => convolvedEisenstein er f y.out (E j))
        (fun j => convolvedEisenstein er g y.out (E j))
      (∀ y, (∀ᵐ x ∂σ, Summable (q y x)) ∧ Integrable (fun x => ∑' j, q y x j) ω) ∧
      ∀ D, continuousDiagonal Disc (canonicalRow hG f) (canonicalRow hG g) D =
        ∫ y in D, ∫ x, ∑' j, q y x j ∂ω ∂dY

set_option maxHeartbeats 7000000 in
theorem lineExpansion (hu : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hi : IsIso (subgroupMultiplication l iU)) (hN : 0 < N) (hr : IsClosedSubgroup rho)
    (hk : IsMaximalCompactSubgroup F G K)
    (hp : LinePlancherel (iU := iU) r hA hT hG hK rho hs hc er w) :
    LineExpansion (iU := iU) r hA hT hG hK rho hs hc er := by
  refine hp.elim fun π h₁ => h₁.elim fun c₀ h₂ => ?_
  have hπ := h₂.1
  have hw := lineWeylEnumeration r hG hπ er h₂.2.1 h₂.2.2.1
  refine h₂.2.2.2.elim fun μM h₃ => ?_
  let _ := h₃.1
  refine h₃.2.2.elim fun n h₄ => h₄.elim fun e h₅ => h₅.elim fun β h₆ => ?_
  refine h₆.2.elim fun Mop h₇ => h₇.2.elim fun κ h₈ => h₈.2.elim fun R h₉ => ?_
  have hb := exists_inducingBasis p iU l hK.isCompact rho hs hc μM e β
  refine hb.elim fun s h₁₀ => h₁₀.elim fun b h₁₁ => h₁₁.elim fun v hv => ?_
  choose E hE using fun j => exists_imaginary_eisensteinContinuation r hA hT hK
    eisensteinMeromorphicContinuation eisensteinImaginaryAxisHolomorphy eisensteinAbsoluteConvergence
    hG hu rho hs hc hk hr (v j) (hv j).1
  refine ⟨μM, h₃.1, h₃.2.1, n, e, β, h₆.1, κ, h₈.1, s, b, v, E, hv, hE, ?_⟩
  have hcoeff (f : C_c(H, ℂ)) (y : Y) (j : s) : ∀ᵐ x ∂σ,
      (κ : ℂ) * inner ℂ ((R f y).val () x) (b j) = convolvedEisenstein er f y.out (E j) x := by
    refine (hE j).elim fun D hd => ?_
    refine ae_inner_row_eq_convolvedEisenstein r hA hT hG hK rho hs hc μM e β er
      (fun t => cond t w 1) (fun t => cond t c₀ (𝟙 M)) Mop hu hi hπ hr hk h₃.2.1 h₆.1
      hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 h₇.1 hN κ (R f y) f y.out ?_
      (hv j).1 (b j) (hv j).2 (E j) D hd.1 hd.2.1 hd.2.2
    intro Φ k u d hf E' D' he
    have heq := h₉.2.2 Φ (fun _ => k) (fun _ => u) (fun _ => d) hf E' D' he.1 he.2.1 he.2.2 f y.out
    rw [show LeftCosetSpace.mk (canonicalRationalSubgroup F G) y.out = y from Quotient.out_eq y] at heq
    exact heq
  intro f g
  have hscale : (((nP () : ℝ≥0∞)⁻¹ * ((1 : ℝ≥0) : ℝ≥0∞)) • σ) = ω := by simp
  have hsum (y : Y) := scaledPair_spec b h₈.1 hscale ((R f y).val ()) ((R g y).val ())
    _ _ (hcoeff f y) (hcoeff g y)
  refine ⟨fun y => ⟨(hsum y).1, (hsum y).2.1⟩, fun D => (h₉.2.1 f g D).trans ?_⟩
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hsum y).2.2)

end Langlands.KazhdanPatterson.RankTwoMoments
