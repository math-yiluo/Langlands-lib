import Langlands.Covering.KazhdanPatterson.KPRankTwoEisensteinDiagonal
import Langlands.Covering.KazhdanPatterson.KPRankTwoDiagonalInterchange
import Langlands.Global.AdelicProperEisensteinRelativeOrthogonality
import Langlands.Global.AdelicWavePacketRationalInvariance
import Langlands.Global.LeftCosetDiagonalSwap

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

private theorem projected_integrals {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [T2Space Z] {m : Measure Z} [IsFiniteMeasure m]
    (P₀ : Submodule ℂ (Lp ℂ 2 m)) [CompleteSpace P₀] {k : Z → Lp ℂ 2 m}
    (hk : Continuous k) {D : Set Z} (hD : IsCompact D) (u : Z → ℂ)
    (he : ∀ T, continuousDiagonal P₀ k k T = ∫ y in T, u y ∂m) :
    ∃ v : Z → ℂ, Integrable v (m.restrict D) ∧ ∀ T, MeasurableSet T →
      (∫ y in T, u y ∂m.restrict D) = ∫ y in T, v y ∂m.restrict D := by
  have ht := P₀ᗮ.orthogonalProjectionOnto.continuous.comp hk
  have hi := (ht.inner (𝕜 := ℂ) ht).continuousOn.integrableOn_compact («μ» := m) hD
  refine ⟨_, hi, ?_⟩
  intro T hT
  rw [Measure.restrict_restrict hT]
  exact (he (T ∩ D)).symm

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  [IsAffine U.X.left] {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  (hG : IsConnectedReductive G) {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)

local notation "H" => AdelicGroupPoints F G
local notation "Y" => CanonicalQuotient F G
local notation "dY" => canonicalMeasure F G
local notation "Λ" => ComplexCharacterParameter F P
local notation "Disc" => discreteSpectrum F G hG
attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace

local notation "Γ" => canonicalRationalSubgroup F G

omit [IsAffine U.X.left] in
include hG in
/-- Joint continuity of a convolved Eisenstein series on the quotient and the relative line. -/
theorem continuous_quotientCoefficient (hu : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    {v : H → ℂ} (hv : IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l v)
    {E : Λ → H → ℂ} {D : Set Λ} (hD : Set.range (imaginaryParameter F P) ⊆ D)
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D)
    (hre : ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries v lam)
    (f : C_c(H, ℂ)) : Continuous fun z : Y × X₁ => convolvedEisenstein er f z.1.out E z.2 := by
  let B := fun x : X₁ => E (imaginaryParameter F P (er x : RealCharacterParameter F P))
  have hB (x : X₁) : IsLeftInvariantUnder F G Γ (B x) := by
    apply LeftCosetSpace.invariant_sup (canonicalSubgroup F G) (Δ := AdelicGroupPoints.rationalSubgroup F G)
    · intro z hz g
      rw [← Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G hz) g]
      exact eisensteinContinuation_relative_splitCentreInvariant r hA hT hG hK hv.2.1 hE hre
        (er x).property (hD ⟨_, rfl⟩) z hz g
    · exact eisensteinContinuation_leftRationalInvariant hK hv.1.1 hu r hA hT hG hE hre (hD ⟨_, rfl⟩)
  have hcB : Continuous B.uncurry := by
    change Continuous fun z : X₁ × H => B z.1 z.2
    have := finiteDimensional_complexCharacterParameter r hG
    have : FiniteDimensional ℝ (RealCharacterParameter F P) :=
      ImaginaryAxis.finiteDimensional_real («X» := rationalCharacters P)
    let full := (Module.finBasis ℝ (RealCharacterParameter F P)).equivFun.symm
    let u := full.symm.toLinearMap.comp ((relativeParameterSpace (F := F) p).subtype.comp er.toLinearMap)
    have he := continuous_eisensteinContinuation_imaginary r hA hT hK eisensteinMeromorphicContinuation
      hG hu rho hN hr hs hc hk hv.1 hE hre hD full
    have hu' := he.comp (((u.continuous_of_finiteDimensional).comp (continuous_fst («Y» := H))).prodMk continuous_snd)
    simpa only [B, Function.comp_def, u, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      Submodule.subtype_apply] using hu'
  apply LeftCosetSpace.continuous_out_prod' Γ (fun z : H × X₁ => convolvedEisenstein er f z.1 E z.2)
  · let u := fun (z : H × X₁) (a : H) => f a * B z.2 (z.1 * a)
    have h : Continuous u.uncurry := (f.continuous.comp continuous_snd).mul
      (hcB.comp ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_fst).mul continuous_snd)))
    apply continuousOn_univ.mp
    exact continuousOn_integral_of_compact_support (f := u) («μ» := Measure.haar) f.hasCompactSupport
      h.continuousOn (fun _ _ _ hy => by simp [u, image_eq_zero_of_notMem_tsupport hy])
  · intro delta g x
    change (∫ a : H, f a * B x ((delta.val * g) * a) ∂Measure.haar) = ∫ a : H, f a * B x (g * a) ∂Measure.haar
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => by dsimp only; rw [mul_assoc, hB x _ delta.property])

/-- The individual product on the quotient and the relative spectral line. -/
def eisensteinPair {J : Type*} (κ : ℝ) (E : J → Λ → H → ℂ) (f g : C_c(H, ℂ))
    (j : J) (z : Y × X₁) : ℂ :=
  scaledPair κ (fun i => convolvedEisenstein er f z.1.out (E i))
    (fun i => convolvedEisenstein er g z.1.out (E i)) z.2 j

private theorem pair_self (a : ℂ) (κ : ℝ) :
    (a * conj a / (κ : ℂ) ^ 2).re = ‖a * conj a / (κ : ℂ) ^ 2‖ := by
  rw [Complex.mul_conj, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re,
    Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))]

private theorem pair_bound (a b : ℂ) (κ : ℝ) :
    ‖a * conj b / (κ : ℂ) ^ 2‖ ≤ ‖a * conj a / (κ : ℂ) ^ 2‖ + ‖b * conj b / (κ : ℂ) ^ 2‖ := by
  simp only [norm_div, norm_mul, Complex.norm_conj, ← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]) (norm_nonneg _)

variable [IsClosedImmersion (iU ≫ p).hom.hom.left]

/-- Expansion with absolute convergence and cutoff integration first. -/
def CutoffExpansion : Prop :=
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
    ∀ (f g : C_c(H, ℂ)) (D : Set Y), IsCompact D →
      let q := eisensteinPair er κ E f g
      (∑' j, ∫⁻ z, ‖q j z‖ₑ ∂((dY).restrict D).prod ω) < ⊤ ∧
      (∀ j, Integrable (q j) (((dY).restrict D).prod ω)) ∧
      continuousDiagonal Disc (canonicalRow hG f) (canonicalRow hG g) D = cutoffSeries ((dY).restrict D) ω q

set_option maxHeartbeats 5500000 in
theorem cutoffExpansion (hu : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    (hp : LineExpansion (iU := iU) r hA hT hG hK rho hs hc er) :
    CutoffExpansion (iU := iU) r hA hT hG hK rho hs hc er := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  let := canonicalQuotient_t2Space F G centralSplitTorusCharacter hG
  let : IsFiniteMeasure dY := connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  let : SecondCountableTopology Y :=
    TopologicalSpace.Quotient.secondCountableTopology (LeftCosetSpace.isOpenQuotientMap_mk Γ).isOpenMap
  refine hp.elim fun μM h₀ => h₀.2.2.elim fun n h₁ => h₁.elim fun e h₂ => h₂.elim fun β h₃ => ?_
  refine h₃.2.elim fun κ h₄ => h₄.2.elim fun s h₅ => h₅.elim fun b h₆ => h₆.elim fun v h₇ => ?_
  refine h₇.elim fun E h₈ => ?_
  refine ⟨μM, h₀.1, h₀.2.1, n, e, β, h₃.1, κ, h₄.1, s, b, v, E, h₈.1, h₈.2.1, ?_⟩
  intro f g D hD
  let q := eisensteinPair er κ E
  have hm (u w : C_c(H, ℂ)) (j : s) : Measurable (q u w j) := by
    refine (h₈.2.1 j).elim fun T ht => ?_
    have h := continuous_quotientCoefficient r hA hT hG hK rho hs hc er hu hN hr hk
      (h₈.1 j).1 ht.1 ht.2.1 ht.2.2
    exact ((h u).measurable.mul (Complex.continuous_conj.comp (h w)).measurable).div_const ((κ : ℂ) ^ 2)
  have hd (u : C_c(H, ℂ)) : DiagonalControl ((dY).restrict D) ω (q u u) := by
    have he := h₈.2.2 u u
    refine ⟨hm u u, fun j z => pair_self _ _, fun y => Measure.smul_absolutelyContinuous.ae_le
      (he.1 y).1, fun y => (he.1 y).2, ?_⟩
    exact projected_integrals Disc (continuous_canonicalRow hG u) hD _ he.2
  have h := diagonal_interchange (hd f) (hd g) (hm f g) (fun j z => pair_bound _ _ _)
  exact ⟨h.1, h.2.1, (h₈.2.2 f g).2 D |>.trans h.2.2⟩

end Langlands.KazhdanPatterson.RankTwoMoments
