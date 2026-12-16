import Langlands.Covering.KazhdanPatterson.KPRankTwoEisensteinLine
import Langlands.Covering.KazhdanPatterson.KPRankTwoLeviBasis
import Langlands.Covering.KazhdanPatterson.KPRankTwoScaledCoefficients
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration

local notation "X₁" => (Fin 1 → ℝ)
local notation "σ" => spectralMeasure 1
local notation "ω" => (((Fintype.card Bool : ℝ≥0∞)⁻¹) • spectralMeasure 1)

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

local notation "Γ" => canonicalRationalSubgroup F G

omit [IsAffine U.X.left] [IsClosedImmersion (iU ≫ p).hom.hom.left] in
private theorem expansion_of_coefficients {s W : Type} [Countable s] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (b : HilbertBasis s ℂ W)
    (hu : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    {κ : ℝ} (hκ : 0 < κ) {v : s → H → ℂ} {E : s → Λ → H → ℂ}
    (hv : ∀ j, IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l (v j))
    (hE : ∀ j, ∃ D : Set Λ, Set.range (imaginaryParameter F P) ⊆ D ∧
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E j lam g) D) ∧
      ∃ c : ℝ, ∀ lam, r.IsRegularParameter hA hT c lam → E j lam = hK.eisensteinSeries (v j) lam)
    {ξ : Measure X₁} (hξ : ξ = ω) (R : C_c(H, ℂ) → Y → Lp W 2 ξ)
    (hR : ∀ f g D, continuousDiagonal Disc (canonicalRow hG f) (canonicalRow hG g) D =
      ∫ y in D, ∫ x, inner ℂ (R f y x) (R g y x) ∂ω ∂dY)
    (hcoeff : ∀ f y j, ∀ᵐ x ∂σ, (κ : ℂ) * inner ℂ (R f y x) (b j) =
      convolvedEisenstein er f y.out (E j) x) :
    EisensteinLineExpansion hG er κ E := by
  subst ξ
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  let := canonicalQuotient_t2Space F G centralSplitTorusCharacter hG
  let : IsFiniteMeasure dY := connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  let : SecondCountableTopology Y :=
    TopologicalSpace.Quotient.secondCountableTopology (LeftCosetSpace.isOpenQuotientMap_mk Γ).isOpenMap
  apply eisensteinLineExpansion hG rho hs hc er κ E r hA hT hK hu hN hr hk hκ hv hE
  intro f g D hD
  let C := fun (u : C_c(H, ℂ)) (j : s) (z : Y × X₁) => convolvedEisenstein er u z.1.out (E j) z.2
  let k := fun (u : C_c(H, ℂ)) (y : Y) => (Disc)ᗮ.orthogonalProjectionOnto (canonicalRow hG u y)
  let a := fun u w y => inner ℂ (k u y) (k w y)
  refine cutoff_of_scaledCoefficients («μ» := (dY).restrict D) b hκ R C a ?_ ?_ ?_ ?_ f g
  · intro u j
    obtain ⟨T, hsub, hm, he⟩ := hE j
    exact (continuous_quotientCoefficient r hA hT hG hK rho hs hc er hu hN hr hk
      (hv j) hsub hm he u).measurable
  · exact fun u y j => Measure.smul_absolutelyContinuous.ae_le (hcoeff u y j)
  · intro u
    have ht := (Disc)ᗮ.orthogonalProjectionOnto.continuous.comp (continuous_canonicalRow hG u)
    exact (ht.inner (𝕜 := ℂ) ht).continuousOn.integrableOn_compact («μ» := dY) hD
  · intro u w T hT
    rw [Measure.restrict_restrict hT]
    exact hR u w (T ∩ D)

/-- Plancherel and the compact mixed expansion in a basis of pointwise Levi eigenforms. -/
def LeviLineExpansion : Prop :=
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
    (∀ j, LeviEigenform p l (v j)) ∧
    (∀ j, ∃ D : Set Λ, Set.range (imaginaryParameter F P) ⊆ D ∧
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E j lam g) D) ∧
      ∃ c : ℝ, ∀ lam, r.IsRegularParameter hA hT c lam → E j lam = hK.eisensteinSeries (v j) lam) ∧
    EisensteinLineExpansion hG er κ E

set_option maxHeartbeats 1600000 in
/-- Construct the expansion with a Levi eigenbasis when the adelic Levi is commutative. -/
theorem leviLineExpansion (hpar : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hcomm : ∀ x y : AdelicGroupPoints F M, x * y = y * x)
    (hu : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hi : IsIso (subgroupMultiplication l iU)) (hN : 0 < N) (hr : IsClosedSubgroup rho)
    (hk : IsMaximalCompactSubgroup F G K)
    (hp : LinePlancherel (iU := iU) r hA hT hG hK rho hs hc er w) :
    LeviLineExpansion (iU := iU) r hA hT hG hK rho hs hc er := by
  refine hp.elim fun π h₁ => h₁.elim fun c₀ h₂ => ?_
  have hπ := h₂.1
  have hw := lineWeylEnumeration r hG hπ er h₂.2.1 h₂.2.2.1
  refine h₂.2.2.2.elim fun μM h₃ => ?_
  let _ := h₃.1
  refine h₃.2.2.elim fun n h₄ => h₄.elim fun e h₅ => h₅.elim fun β h₆ => ?_
  refine h₆.2.elim fun Mop h₇ => h₇.2.elim fun κ h₈ => h₈.2.elim fun R h₉ => ?_
  obtain ⟨s, b, v, hv, he⟩ := exists_leviBasis p iU l hK rho hs hc μM e β hG hpar hu hl hr hk
    hcomm h₆.1.1 h₆.1.2.1 h₆.1.2.2.1 h₆.1.2.2.2
  choose E hE using fun j => exists_imaginary_eisensteinContinuation r hA hT hK
    eisensteinMeromorphicContinuation eisensteinImaginaryAxisHolomorphy eisensteinAbsoluteConvergence
    hG hu rho hs hc hk hr (v j) (hv j).1
  refine ⟨μM, h₃.1, h₃.2.1, n, e, β, h₆.1, κ, h₈.1, s, b, v, E, hv, he, hE, ?_⟩
  have hcoeff (f : C_c(H, ℂ)) (y : Y) (j : s) : ∀ᵐ x ∂σ,
      (κ : ℂ) * inner ℂ ((R f y).val () x) (b j) = convolvedEisenstein er f y.out (E j) x := by
    refine (hE j).elim fun D hd => ?_
    refine ae_inner_row_eq_convolvedEisenstein r hA hT hG hK rho hs hc μM e β er
      (fun t => cond t w 1) (fun t => cond t c₀ (𝟙 M)) Mop hu hi hπ hr hk h₃.2.1 h₆.1
      hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 h₇.1 hN κ (R f y) f y.out ?_
      (hv j).1 (b j) (hv j).2 (E j) D hd.1 hd.2.1 hd.2.2
    intro Φ k u d hf E' D' he
    have heq := h₉.2.2 Φ (fun _ => k) (fun _ => u) (fun _ => d) hf E' D' he.1 he.2.1 he.2.2 f y.out
    have hy : LeftCosetSpace.mk Γ y.out = y := Quotient.out_eq y
    exact (congrArg (fun z : Y => (Fintype.card Bool : ℂ) * ((κ : ℂ) *
      ∫ x, inner ℂ ((R f z).val () x) (Φ.val () x) ∂ω)) hy.symm).trans heq
  have hscale : (((nP () : ℝ≥0∞)⁻¹ * ((1 : ℝ≥0) : ℝ≥0∞)) • σ) = ω := by simp
  exact expansion_of_coefficients r hA hT hG hK rho hs hc er b hu hN hr hk h₈.1
    (fun j => (hv j).1) hE hscale (fun f y => (R f y).val ()) h₉.2.1 hcoeff

end Langlands.KazhdanPatterson.RankTwoMoments
