import Langlands.Covering.KazhdanPatterson.KPRankTwoPacketEvaluation
import Langlands.Global.AdelicRelativeSpectralTransformScaleProof

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration

section Rows
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
  (P : Submodule ℂ (Lp ℂ 2 ν)) (U : W →ₗᵢ[ℂ] Lp ℂ 2 ν) (hu : LinearMap.range U.toLinearMap = Pᗮ)

/-- Pull back a row to the spectral space along an isometry onto the continuous part. -/
def rowTransform (hu : LinearMap.range U.toLinearMap = Pᗮ) (v : Lp ℂ 2 ν) : W :=
  Classical.choose (show Pᗮ.starProjection v ∈ LinearMap.range U.toLinearMap by
    rw [hu]
    exact (Pᗮ.orthogonalProjectionOnto v).property)

theorem rowTransform_spec (v : Lp ℂ 2 ν) :
    U (rowTransform P U hu v) = Pᗮ.starProjection v := by
  exact Classical.choose_spec (show Pᗮ.starProjection v ∈ LinearMap.range U.toLinearMap by
    rw [hu]
    exact (Pᗮ.orthogonalProjectionOnto v).property)

theorem rowTransform_inner (v : Lp ℂ 2 ν) (x : W) :
    inner ℂ (rowTransform P U hu v) x = inner ℂ v (U x) := by
  rw [← U.inner_map_map, rowTransform_spec]
  have hx : U x ∈ Pᗮ := hu ▸ (show U x ∈ LinearMap.range U.toLinearMap from ⟨x, rfl⟩)
  have h := Submodule.starProjection_inner_eq_zero v (U x) hx
  rw [inner_sub_left, sub_eq_zero] at h
  exact h.symm

theorem continuous_rowTransform : Continuous (rowTransform P U hu) := by
  have he : U ∘ rowTransform P U hu = Pᗮ.starProjection := funext (rowTransform_spec P U hu)
  apply U.isometry.isEmbedding.continuous_iff.mpr
  rw [he]
  exact ContinuousLinearMap.continuous _

theorem continuousDiagonal_rowTransform [CompleteSpace P] (k m : Y → Lp ℂ 2 ν) (D : Set Y) :
    continuousDiagonal P k m D = ∫ y in D,
      inner ℂ (rowTransform P U hu (k y)) (rowTransform P U hu (m y)) ∂ν := by
  unfold continuousDiagonal
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← U.inner_map_map, rowTransform_spec, rowTransform_spec]
  rfl

end Rows

private theorem unit_inner {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {Z : Type*} [MeasurableSpace Z] {ν₀ : Measure Z} (q : ℕ)
    {V : Submodule ℂ (PiLp 2 fun _ : Unit => Lp B 2
      (((((∑ _ : Unit, q) : ℕ) : ℝ≥0∞)⁻¹ * ((1 : NNReal) : ℝ≥0∞)) • ν₀))}
    (a b : V) : inner ℂ a b =
      ∫ x, inner ℂ (a.val () x) (b.val () x) ∂((q : ℝ≥0∞)⁻¹ • ν₀) := by
  refine (PiLp.inner_apply a.val b.val).trans ((Fintype.sum_unique _).trans ?_)
  rw [MeasureTheory.L2.inner_def]
  have he : (((((∑ _ : Unit, q) : ℕ) : ℝ≥0∞)⁻¹ * ((1 : NNReal) : ℝ≥0∞)) • ν₀) =
      (q : ℝ≥0∞)⁻¹ • ν₀ := by simp
  exact congrArg (fun ν => ∫ x, inner ℂ (a.val () x) (b.val () x) ∂ν) he

private theorem submodule_rows {B Y J : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [MeasurableSpace Y] [TopologicalSpace Y] {ν : Measure Y}
    (P : Submodule ℂ (Lp ℂ 2 ν)) [CompleteSpace P] (q : ℕ) {V : Submodule ℂ B}
    (U : V →ₗᵢ[ℂ] Lp ℂ 2 ν) (hu : LinearMap.range U.toLinearMap = Pᗮ)
    (k : J → Y → Lp ℂ 2 ν) (hk : ∀ f, Continuous (k f)) :
    ∃ R : J → Y → V, (∀ f, Continuous (R f)) ∧
      (∀ f g D, continuousDiagonal P (k f) (k g) D =
        ∫ y in D, inner ℂ (R f y) (R g y) ∂ν) ∧
      ∀ f y (Φ : V) (z : ℂ), (q : ℂ) * (z * inner ℂ (R f y) Φ) =
        inner ℂ (k f y) ((q : ℂ) • z • U Φ) := by
  have hcont := continuous_rowTransform (W := ↥V) P U hu
  have heval := rowTransform_inner (W := ↥V) P U hu
  refine ⟨fun f y => rowTransform (W := ↥V) P U hu (k f y), ?_, ?_, ?_⟩
  · intro f
    exact Continuous.comp hcont (hk f)
  · intro f g D
    exact continuousDiagonal_rowTransform (W := ↥V) P U hu (k f) (k g) D
  · intro f y Φ z
    rw [heval, inner_smul_right, inner_smul_right]


set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000 in
private theorem family_rows {Z Y J X : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    [TopologicalSpace Y] [MeasurableSpace X] {ν₁ : Measure X} {B : Submodule ℂ (Lp ℂ 2 ν₁)}
    {ν₀ : Measure Z} {ν : Measure Y}
    (P : Submodule ℂ (Lp ℂ 2 ν)) [CompleteSpace P] (q : ℕ)
    {V : Submodule ℂ (PiLp 2 fun _ : Unit => Lp B 2
      (((((∑ _ : Unit, q) : ℕ) : ℝ≥0∞)⁻¹ * ((1 : NNReal) : ℝ≥0∞)) • ν₀))}
    (U : V →ₗᵢ[ℂ] Lp ℂ 2 ν) (hu : LinearMap.range U.toLinearMap = Pᗮ)
    (k : J → Y → Lp ℂ 2 ν) (hk : ∀ f, Continuous (k f)) :
    ∃ R : J → Y → V, (∀ f, Continuous (R f)) ∧
      (∀ f g D, continuousDiagonal P (k f) (k g) D =
        ∫ y in D, ∫ x, inner ℂ ((R f y).val () x) ((R g y).val () x) ∂((q : ℝ≥0∞)⁻¹ • ν₀) ∂ν) ∧
      ∀ f y (Φ : V) (z : ℂ), (q : ℂ) * (z * ∫ x, inner ℂ ((R f y).val () x) (Φ.val () x)
        ∂((q : ℝ≥0∞)⁻¹ • ν₀)) =
        inner ℂ (k f y) ((q : ℂ) • z • U Φ) := by
  have hrw := submodule_rows (V := V) P q U hu k hk
  refine hrw.elim fun R hR => ⟨R, hR.1, ?_, ?_⟩
  · intro f g D
    refine (hR.2.1 f g D).trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact unit_inner (B := ↥B) (V := V) (ν₀ := ν₀) q (R f y) (R g y)
  · intro f y Φ z
    rw [← unit_inner (B := ↥B) (V := V) (ν₀ := ν₀) q (R f y) Φ]
    exact hR.2.2 f y Φ z

section Single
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
  (hc : AdelicDifferentialCommutator F G hs) (μM : Measure (AdelicGroupPoints F M))
  [μM.IsHaarMeasure] {n m : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
  (β : (Fin n → ℝ) → ℝ) (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
  {T : Type} [Fintype T] [Nonempty T] (τ : T → (Fin m → ℝ) → (Fin m → ℝ))
  (hτ : ∀ t, MeasurePreserving (τ t) volume volume)

local notation "H" => AdelicGroupPoints F G
local notation "Y" => CanonicalQuotient F G
local notation "dY" => canonicalMeasure F G
local notation "Λ" => ComplexCharacterParameter F P
local notation "Disc" => discreteSpectrum F G hG
local notation "nP" => (fun _ : Unit => ∑ _ : Unit, Fintype.card T)
variable (Mop : T → (Fin n → ℝ) →
  inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β →L[ℂ]
  inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β)

local notation "S" => relativeSymmetricFamilySpace (P := fun _ : Unit => P)
  (M := fun _ => M) (U := fun _ => U) (p := fun _ => p) (fun _ => hK) rho hs hc
  (fun _ => iU) (fun _ => l) (fun _ => μM) (fun _ => n) (fun _ => e) (fun _ => β)
  (fun _ => m) nP 1 one_ne_zero (fun _ _ => T) (fun _ => er) (fun _ _ => τ)
  (fun _ _ => hτ) (fun _ _ => Mop)
local notation "SmoothFamily" => IsRelativeSmoothCompactFamily (P := fun _ : Unit => P)
  (M := fun _ => M) (U := fun _ => U) (p := fun _ => p) (fun _ => hK) rho hs hc
  (fun _ => iU) (fun _ => l) (fun _ => μM) (fun _ => n) (fun _ => e) (fun _ => β)
  (fun _ => m) nP 1

attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace
set_option maxHeartbeats 1500000 in
omit [IsAffineHom G.X.hom] [IsAffine U.X.left] [IsClosedImmersion p.hom.hom.left]
  [IsClosedImmersion (iU ≫ p).hom.hom.left] [μM.IsHaarMeasure] [Nonempty T] in
private theorem canonical_rows (L : S →ₗᵢ[ℂ] Lp ℂ 2 dY)
    (hL : LinearMap.range L.toLinearMap = (Disc)ᗮ) :
    ∃ R : C_c(H, ℂ) → Y → S,
      (∀ f, Continuous (R f)) ∧
      (∀ f g D, continuousDiagonal Disc (canonicalRow hG f) (canonicalRow hG g) D =
        ∫ y in D, ∫ x, inner ℂ ((R f y).val () x) ((R g y).val () x)
          ∂(((Fintype.card T : ℝ≥0∞)⁻¹) • spectralMeasure m) ∂dY) ∧
      ∀ f y (Φ : S) (z : ℂ), (Fintype.card T : ℂ) * (z *
        ∫ x, inner ℂ ((R f y).val () x) (Φ.val () x) ∂(((Fintype.card T : ℝ≥0∞)⁻¹) • spectralMeasure m)) =
        inner ℂ (canonicalRow hG f y) ((Fintype.card T : ℂ) • z • L Φ) := by
  have h := family_rows (ν₀ := spectralMeasure m)
    (B := inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β) (V := S)
    Disc (Fintype.card T) L hL (canonicalRow hG) (continuous_canonicalRow hG)
  exact h


set_option Elab.async false in
set_option maxHeartbeats 2600000 in
/-- In a single minimal parabolic class, the complementary diagonal is a spectral
integral of Weyl-compatible rows. Their values against smooth compactly supported
families are given by the convolved Eisenstein integrals up to a common scale. -/
theorem exists_rowTransform (π : P ⟶ M) (hp : IsMinimalParabolicSubgroup p)
    (hu : LeviSubgroup.IsGeometricUnipotentRadical iU) (hi : IsIso (subgroupMultiplication l iU))
    (hπ : l ≫ π = 𝟙 M) (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    (hspan : (Disc)ᗮ = parabolicSpectrum hK rho hs hc iU l r hA hT)
    (hμ : IsIwasawaCompatibleMeasure K hK.isCompact p iU l μM)
    (hb : Continuous β ∧ HasCompactSupport β ∧ (∀ y, 0 ≤ β y) ∧ ∫ y, β y = 1)
    (w : T → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)) (cw : T → (M ⟶ M))
    (hw : ∀ t, IsWeylConjugation p l p l (w t) (cw t))
    (hinj : Function.Injective (fun t => weylParameter l (cw t) π))
    (hsur : ∀ s ∈ weylParameterSet p l p l π, ∃ t, weylParameter l (cw t) π = s)
    (ht : ∀ t y, (er (τ t y) : RealCharacterParameter F P) = realWeylParameter l (cw t) π (er y))
    (hop : ∀ t, IsImaginaryIntertwiningOperator hK hK rho hs hc iU l a r hA hT iU l π
      (w t) (cw t) μM μM e e β β (Mop t)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ R : C_c(H, ℂ) → Y → S,
      (∀ f, Continuous (R f)) ∧
      (∀ f g D, continuousDiagonal Disc (canonicalRow hG f) (canonicalRow hG g) D =
        ∫ y in D, ∫ x, inner ℂ ((R f y).val () x) ((R g y).val () x)
          ∂(((Fintype.card T : ℝ≥0∞)⁻¹) • spectralMeasure m) ∂dY) ∧
      ∀ (Φ : S) (k : Unit → ℕ) (v : ∀ i, Fin (k i) → H → ℂ)
        (c : ∀ i, Fin (k i) → (Fin m → ℝ) → ℂ), SmoothFamily k v c Φ.val →
        ∀ (E : Fin (k ()) → Λ → H → ℂ) (D : Set Λ), Set.range (imaginaryParameter F P) ⊆ D →
        (∀ j g, IsMeromorphicInCoordinatesOn (fun lam => E j lam g) D) →
        (∀ j, ∃ b : ℝ, ∀ lam, r.IsRegularParameter hA hT b lam → E j lam = hK.eisensteinSeries (v () j) lam) →
        ∀ f g, (Fintype.card T : ℂ) * ((κ : ℂ) * ∫ x,
          inner ℂ ((R f (LeftCosetSpace.mk (canonicalRationalSubgroup F G) g)).val () x) (Φ.val () x)
            ∂(((Fintype.card T : ℝ≥0∞)⁻¹) • spectralMeasure m)) = packetEvaluation er f (c ()) E g := by
  have htr := @relativeSpectralTransformScale F inferInstance inferInstance G
    inferInstance inferInstance inferInstance hG Unit inferInstance
    (fun _ => P) (fun _ => M) (fun _ => U) (fun _ => A)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => p) (fun _ => inferInstance) (fun _ => iU) (fun _ => l) (fun _ => inferInstance)
    (fun _ => a) (fun _ => r) (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => hA) (fun _ => hT) (fun _ => π) (fun _ => hu)
    (fun _ => hi) (fun _ => hπ) K (fun _ => hK) N d rho hs hc hk hr P inferInstance p inferInstance hp hK (fun _ => le_rfl)
    (fun _ => μM) (fun _ => inferInstance) (fun _ => hμ) (fun _ => n) (fun _ => e) (fun _ => β) (fun _ => hb)
    (fun _ => m) (fun _ => er) (fun _ _ => T) (fun _ _ => inferInstance)
    (fun _ _ => w) (fun _ _ => cw) (fun _ _ => hw)
    (fun _ _ => hinj) (fun _ _ => hsur) (fun _ _ => ‹Nonempty T›) (fun _ _ => τ) (fun _ _ => ht)
    (fun _ _ => hτ) (fun _ _ => Mop) (fun _ _ => hop)

  refine htr.elim fun κ h => h.2.elim fun L hspec => ?_
  have hκ := h.1
  have he := hspec.2.1
  have hl := hspec.2.2
  have hL : LinearMap.range L.toLinearMap = (Disc)ᗮ := (hl ()).trans hspan.symm
  have hrw := canonical_rows (iU := iU) (l := l) hG hK rho hs hc μM e β er τ hτ Mop L hL
  refine ⟨κ, hκ, ?_⟩
  refine hrw.elim fun R hR => ?_
  refine ⟨R, ?_, ?_, ?_⟩
  · exact hR.1
  · exact hR.2.1
  · intro Φ k v c hΦ E D hD hE hre f g
    have hrep := he Φ k v c hΦ (fun i => by cases i; exact E) (fun _ => D) (fun _ => hD)
      (fun i => by cases i; exact hE) (fun i => by cases i; exact hre)
    have hneq : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    refine (hR.2.2 f _ Φ (κ : ℂ)).trans ?_
    refine canonicalRow_inner_packet r hA hT hG hK rho hs hc er hu hN hr hk (hΦ.1 ()) (hΦ.2.1 ())
      hD hE hre ?_ f g
    refine (Lp.coeFn_smul (Fintype.card T : ℂ) ((κ : ℂ) • L Φ)).trans ?_
    filter_upwards [hrep] with y hy
    simp only [Pi.smul_apply, smul_eq_mul, hy, Fintype.sum_unique, mul_inv_cancel_left₀ hneq]

end Single
end Langlands.KazhdanPatterson.RankTwoMoments
