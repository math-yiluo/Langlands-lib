import Langlands.Covering.KazhdanPatterson.KPRankTwoSymmetricPacket
import Langlands.Covering.KazhdanPatterson.KPRankTwoPacketEvaluation

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
section Convolution
variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffine U.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  (hG : IsConnectedReductive G) {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs) {n k : ℕ}
  (e : (Fin n → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)

local notation "H" => AdelicGroupPoints F G
local notation "dY" => canonicalMeasure F G
local notation "X" => (Fin n → ℝ)
local notation "Λ" => ComplexCharacterParameter F P

omit [IsAffine U.X.left] in
include hG in
private theorem continuous_relative (hu : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    {v : H → ℂ} (hv : IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l v)
    {E : Λ → H → ℂ} {D : Set Λ} (hD : Set.range (imaginaryParameter F P) ⊆ D)
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D)
    (hre : ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries v lam) :
    Continuous fun q : X × H => E (imaginaryParameter F P (e q.1 : RealCharacterParameter F P)) q.2 := by
  have := finiteDimensional_complexCharacterParameter r hG
  have : FiniteDimensional ℝ (RealCharacterParameter F P) :=
    ImaginaryAxis.finiteDimensional_real («X» := rationalCharacters P)
  let full := (Module.finBasis ℝ (RealCharacterParameter F P)).equivFun.symm
  let u := full.symm.toLinearMap.comp ((relativeParameterSpace (F := F) p).subtype.comp e.toLinearMap)
  have he := continuous_eisensteinContinuation_imaginary r hA hT hK eisensteinMeromorphicContinuation
    hG hu rho hN hr hs hc hk hv.1 hE hre hD full
  have hu' := he.comp (((u.continuous_of_finiteDimensional).comp (continuous_fst (Y := H))).prodMk continuous_snd)
  simpa only [Function.comp_def, u, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    Submodule.subtype_apply] using hu'

/-- The coefficient of an imaginary Eisenstein series after right convolution. -/
def convolvedEisenstein (f : C_c(H, ℂ)) (g : H) (E : Λ → H → ℂ) (x : X) : ℂ :=
  rightConvolution F G f (E (imaginaryParameter F P (e x : RealCharacterParameter F P))) g

omit [IsAffine U.X.left] in
include hG in
theorem continuous_convolvedEisenstein (hu : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    {v : H → ℂ} (hv : IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l v)
    {E : Λ → H → ℂ} {D : Set Λ} (hD : Set.range (imaginaryParameter F P) ⊆ D)
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D)
    (hre : ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries v lam)
    (f : C_c(H, ℂ)) (g : H) : Continuous (convolvedEisenstein e f g E) := by
  have h := continuous_relative r hA hT hG hK rho hs hc e hu hN hr hk hv hD hE hre
  let u := fun (x : X) (y : H) => f y * E (imaginaryParameter F P (e x : RealCharacterParameter F P)) (g * y)
  have h' : Continuous u.uncurry := (f.continuous.comp continuous_snd).mul
    (h.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)))
  apply continuousOn_univ.mp
  exact continuousOn_integral_of_compact_support (f := u) («μ» := Measure.haar) f.hasCompactSupport
    h'.continuousOn (fun _ _ _ hy => by simp [u, image_eq_zero_of_notMem_tsupport hy])

omit [IsAffine U.X.left] in
include hG in
private theorem packet_identity (hu : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    {v : H → ℂ} (hv : IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l v)
    {E : Λ → H → ℂ} {D : Set Λ} (hD : Set.range (imaginaryParameter F P) ⊆ D)
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D)
    (hre : ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hK.eisensteinSeries v lam)
    {u : Fin k → H → ℂ} {E' : Fin k → Λ → H → ℂ} {D' : Set Λ}
    (hu' : ∀ j, IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l (u j))
    (hE' : IsEisensteinContinuation hK r hA hT u E' D')
    {c : X → ℂ} (hcd : Continuous c) (hcc : HasCompactSupport c)
    {d : Fin k → X → ℂ} (hd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (d j) ∧ HasCompactSupport (d j))
    (b : ℂ) (he : ∀ g, (∫ y, ∑ q, d q y * E' q (imaginaryParameter F P (e y : RealCharacterParameter F P)) g
      ∂spectralMeasure n) = b * ∫ x, c x * E (imaginaryParameter F P (e x : RealCharacterParameter F P)) g
      ∂spectralMeasure n) (f : C_c(H, ℂ)) (g : H) :
    packetEvaluation e f d E' g = b * ∫ x, c x * convolvedEisenstein e f g E x ∂spectralMeasure n := by
  have := isFiniteMeasureOnCompacts_spectralMeasure n
  let B := fun x : X => E (imaginaryParameter F P (e x : RealCharacterParameter F P))
  let C := fun (q : Fin k) (x : X) => E' q (imaginaryParameter F P (e x : RealCharacterParameter F P))
  have h₁ := rightConvolution_packet_eq (ν := spectralMeasure n) f.continuous f.hasCompactSupport
    (c := fun _ : Fin 1 => c) (fun _ => hcd) (fun _ => hcc) (Φ := fun _ => B)
    (fun _ => continuous_relative r hA hT hG hK rho hs hc e hu hN hr hk hv hD hE hre) g
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at h₁
  have h₂ := rightConvolution_packet_eq (ν := spectralMeasure n) f.continuous f.hasCompactSupport
    (fun j => (hd j).1.continuous) (fun j => (hd j).2) (Φ := C)
    (fun j => continuous_relative r hA hT hG hK rho hs hc e hu hN hr hk (hu' j) hE'.1
      (hE'.2.1 j) (hE'.2.2 j)) g
  refine h₂.symm.trans (Eq.trans ?_ (congrArg (b * ·) h₁))
  unfold rightConvolution C B
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [he, mul_left_comm])

end Convolution

section Transfer
local notation "X₁" => (Fin 1 → ℝ)
local notation "σ" => spectralMeasure 1
local notation "ω" => (((Fintype.card Bool : ℝ≥0∞)⁻¹) • spectralMeasure 1)

private theorem ae_lineCoefficient_of_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : Bool → X₁ → E →L[ℂ] E) (v : E) (ν : Measure X₁) (hν : ν = ω) (Z : Lp E 2 ν)
    (hA : ∀ b x v w, inner ℂ (A b x v) (A b x w) = inner ℂ v w)
    (hR : ∀ b, ∀ᵐ x ∂σ, Z (lineAction b x) = A b x (Z x))
    {κ : ℂ} {g : X₁ → ℂ} (hg : LocallyIntegrable g σ)
    (ht : ∀ c : X₁ → ℂ, ContDiff ℝ (⊤ : ℕ∞) c → HasCompactSupport c →
      κ * (∫ x, inner ℂ (Z x) (reflectedTest A v c x) ∂ω) = ∫ x, c x * g x ∂σ) :
    ∀ᵐ x ∂σ, κ * inner ℂ (Z x) v = g x := by
  subst ν
  exact ae_lineCoefficient A v Z hA hR hg ht

end Transfer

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
  (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure] {n : ℕ}
  (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (β : (Fin n → ℝ) → ℝ)
  (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)

local notation "H" => AdelicGroupPoints F G
local notation "X₁" => (Fin 1 → ℝ)
local notation "V" => inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β
local notation "dV" => inducedL2Measure K hK.isCompact l μM e β

attribute [local irreducible] inducedHilbertSpace

variable {π : P ⟶ M} (w : Bool → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
  (cw : Bool → (M ⟶ M)) (Mop : Bool → (Fin n → ℝ) →
    inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β →L[ℂ]
    inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β)
local notation "L" => lineIntertwiner (iU := iU) (l := l) hK rho hs hc μM e β er Mop

variable (hu : LeviSubgroup.IsGeometricUnipotentRadical iU) (hi : IsIso (subgroupMultiplication l iU))
  (hπ : l ≫ π = 𝟙 M) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
  (hμ : IsIwasawaCompatibleMeasure K hK.isCompact p iU l μM)
  (hb : Continuous β ∧ HasCompactSupport β ∧ (∀ y, 0 ≤ β y) ∧ ∫ y, β y = 1)
  (hw : ∀ t, IsWeylConjugation p l p l (w t) (cw t))
  (hinj : Function.Injective (fun t => weylParameter l (cw t) π))
  (hsur : ∀ s ∈ weylParameterSet p l p l π, ∃ t, weylParameter l (cw t) π = s)
  (ht : ∀ t y, (er (lineAction t y) : RealCharacterParameter F P) = realWeylParameter l (cw t) π (er y))
  (hop : ∀ t, IsImaginaryIntertwiningOperator hK hK rho hs hc iU l a r hA hT iU l π
    (w t) (cw t) μM μM e e β β (Mop t))

include hG hu hi hπ hr hk hμ hb hw hop
local notation "Λ" => ComplexCharacterParameter F P
local notation "σ" => spectralMeasure 1
local notation "nP" => (fun _ : Unit => ∑ _ : Unit, Fintype.card Bool)
local notation "S" => relativeSymmetricFamilySpace (P := fun _ : Unit => P)
  (M := fun _ => M) (U := fun _ => U) (p := fun _ => p) (fun _ => hK) rho hs hc
  (fun _ => iU) (fun _ => l) (fun _ => μM) (fun _ => n) (fun _ => e) (fun _ => β)
  (fun _ => 1) nP 1 one_ne_zero (fun _ _ => Bool) (fun _ => er) (fun _ _ => lineAction)
  (fun _ _ => measurePreserving_lineAction) (fun _ _ => Mop)
local notation "SmoothFamily" => IsRelativeSmoothCompactFamily (P := fun _ : Unit => P)
  (M := fun _ => M) (U := fun _ => U) (p := fun _ => p) (fun _ => hK) rho hs hc
  (fun _ => iU) (fun _ => l) (fun _ => μM) (fun _ => n) (fun _ => e) (fun _ => β)
  (fun _ => 1) nP 1

local notation "ω" => (((Fintype.card Bool : ℝ≥0∞)⁻¹) • spectralMeasure 1)

include hinj hsur ht in
set_option maxHeartbeats 5200000 in
/-- The transformed row tested on an inducing vector is the convolved
Eisenstein series almost everywhere, up to the common Plancherel scale. -/
theorem ae_inner_row_eq_convolvedEisenstein (hN : 0 < N) (κ : ℂ) (R : S)
    (f : C_c(H, ℂ)) (g : H)
    (htest : ∀ (Φ : S) (k : ℕ) (u : Fin k → H → ℂ) (d : Fin k → X₁ → ℂ),
      SmoothFamily (fun _ => k) (fun _ => u) (fun _ => d) Φ.val →
      ∀ (E' : Fin k → Λ → H → ℂ) (D' : Set Λ), IsEisensteinContinuation hK r hA hT u E' D' →
      (Fintype.card Bool : ℂ) * (κ * ∫ x, inner ℂ (R.val () x) (Φ.val () x) ∂ω) = packetEvaluation er f d E' g)
    {v : H → ℂ} (hv : IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p iU l v)
    (h : V) (hh : ⇑(h : Lp ℂ 2 dV) =ᵐ[dV] inducedRestriction K p l v)
    (E : Λ → H → ℂ) (D : Set Λ) (hD : Set.range (imaginaryParameter F P) ⊆ D)
    (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D)
    (hre : ∃ b : ℝ, ∀ lam, r.IsRegularParameter hA hT b lam → E lam = hK.eisensteinSeries v lam) :
    ∀ᵐ x ∂σ, κ * inner ℂ (R.val () x) h = convolvedEisenstein er f g E x := by
  have := isFiniteMeasureOnCompacts_spectralMeasure 1
  have hli := (continuous_convolvedEisenstein r hA hT hG hK rho hs hc er hu hN hr hk hv hD hE hre f g).locallyIntegrable
    («μ» := spectralMeasure 1)
  have hscale : (((∑ _ : Unit, Fintype.card Bool : ℕ) : ℝ≥0∞)⁻¹ * ((1 : ℝ≥0) : ℝ≥0∞)) • σ = ω := by simp
  have hrow := R.property () ()
  refine ae_lineCoefficient_of_eq L h _ hscale (R.val ()) (lineIntertwiner_inner r hA hT hG hK rho hs hc μM e β er w cw Mop
    hu hi hπ hr hk hμ hb hw hop) hrow hli ?_
  intro c hcd hcc
  have hp := exists_reflectedPacket r hA hT hG hK rho hs hc μM e β er w cw Mop hu hi hπ hr hk hμ hb
    hw hinj hsur ht hop hv h hh hcd hcc E D hD hE hre
  refine hp.elim fun Φ h₁ => h₁.elim fun k h₂ => h₂.elim fun u h₃ => h₃.elim fun d h₄ => ?_
  refine h₄.elim fun E' h₅ => h₅.elim fun D' h₆ => ?_
  have htest' := htest Φ k u d h₆.2.1 E' D' h₆.2.2.1
  have hid := packet_identity r hA hT hG hK rho hs hc er hu hN hr hk hv hD hE hre (h₆.2.1.1 ())
    h₆.2.2.1 hcd.continuous hcc (h₆.2.1.2.1 ()) _ h₆.2.2.2 f g
  apply mul_left_cancel₀ (show (Fintype.card Bool : ℂ) ≠ 0 by simp)
  refine Eq.trans ?_ (htest'.trans hid)
  refine congrArg ((Fintype.card Bool : ℂ) * ·) (congrArg (κ * ·) ?_)
  apply integral_congr_ae
  have hvalω : Φ.val () =ᵐ[ω] reflectedTest L h c := Measure.smul_absolutelyContinuous.ae_le h₆.1
  filter_upwards [hvalω] with x hval
  rw [hval]

end Langlands.KazhdanPatterson.RankTwoMoments
