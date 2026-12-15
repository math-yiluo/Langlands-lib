import Langlands.Covering.KazhdanPatterson.KPRankTwoRowTransform
import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylLine
import Langlands.Global.AdelicIwasawaCompatibleMeasureProof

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
local notation "X₁" => (Fin 1 → ℝ)

attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace

/-- A Plancherel realization of canonical rows on a relative line, with the two
Weyl operators indexed by the identity and the specified reflection. -/
def LinePlancherel : Prop :=
  ∃ (π : P ⟶ M) (c₀ : M ⟶ M), l ≫ π = 𝟙 M ∧ IsWeylConjugation p l p l w c₀ ∧
  weylParameter l c₀ π ≠ weylParameter l (𝟙 M) π ∧
  ∃ μM : Measure (AdelicGroupPoints F M), μM.IsHaarMeasure ∧
    IsIwasawaCompatibleMeasure K hK.isCompact p iU l μM ∧
  ∃ (n : ℕ) (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (β : (Fin n → ℝ) → ℝ),
    (Continuous β ∧ HasCompactSupport β ∧ (∀ y, 0 ≤ β y) ∧ ∫ y, β y = 1) ∧
  ∃ Mop : Bool → (Fin n → ℝ) →
        inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β →L[ℂ]
        inducedHilbertSpace K hK.isCompact rho hs hc p iU l μM e β,
    (∀ b, IsImaginaryIntertwiningOperator hK hK rho hs hc iU l a r hA hT iU l π
        (cond b w 1) (cond b c₀ (𝟙 M)) μM μM e e β β (Mop b)) ∧
    let S := relativeSymmetricFamilySpace (P := fun _ : Unit => P)
      (M := fun _ => M) (U := fun _ => U) (p := fun _ => p) (fun _ => hK) rho hs hc
      (fun _ => iU) (fun _ => l) (fun _ => μM) (fun _ => n) (fun _ => e) (fun _ => β)
      (fun _ => 1) nP 1 one_ne_zero (fun _ _ => Bool) (fun _ => er) (fun _ _ => lineAction)
      (fun _ _ => measurePreserving_lineAction) (fun _ _ => Mop)
    ∃ κ : ℝ, 0 < κ ∧ ∃ R : C_c(H, ℂ) → Y → S,
      (∀ f, Continuous (R f)) ∧
      (∀ f g D, continuousDiagonal Disc (canonicalRow hG f) (canonicalRow hG g) D =
        ∫ y in D, ∫ x, inner ℂ ((R f y).val () x) ((R g y).val () x)
          ∂(((Fintype.card Bool : ℝ≥0∞)⁻¹) • spectralMeasure 1) ∂dY) ∧
      ∀ (Φ : S) (k : Unit → ℕ) (v : ∀ i, Fin (k i) → H → ℂ)
        (c : ∀ i, Fin (k i) → X₁ → ℂ),
        IsRelativeSmoothCompactFamily (P := fun _ : Unit => P)
          (M := fun _ => M) (U := fun _ => U) (p := fun _ => p) (fun _ => hK) rho hs hc
          (fun _ => iU) (fun _ => l) (fun _ => μM) (fun _ => n) (fun _ => e) (fun _ => β)
          (fun _ => 1) nP 1 k v c Φ.val →
        ∀ (E : Fin (k ()) → Λ → H → ℂ) (D : Set Λ), Set.range (imaginaryParameter F P) ⊆ D →
        (∀ j g, IsMeromorphicInCoordinatesOn (fun lam => E j lam g) D) →
        (∀ j, ∃ b : ℝ, ∀ lam, r.IsRegularParameter hA hT b lam → E j lam = hK.eisensteinSeries (v () j) lam) →
        ∀ f g, (Fintype.card Bool : ℂ) * ((κ : ℂ) * ∫ x,
          inner ℂ ((R f (LeftCosetSpace.mk (canonicalRationalSubgroup F G) g)).val () x) (Φ.val () x)
            ∂(((Fintype.card Bool : ℝ≥0∞)⁻¹) • spectralMeasure 1)) = packetEvaluation er f (c ()) E g

private theorem weight (n : ℕ) : ∃ β : (Fin n → ℝ) → ℝ,
    Continuous β ∧ HasCompactSupport β ∧ (∀ y, 0 ≤ β y) ∧ ∫ y, β y = 1 := by
  let b : ContDiffBump (0 : Fin n → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨b.normed volume, b.continuous_normed, b.hasCompactSupport_normed,
    b.nonneg_normed, b.integral_normed⟩

theorem linePlancherel (π : P ⟶ M) (hp : IsMinimalParabolicSubgroup p)
    (hu : LeviSubgroup.IsGeometricUnipotentRadical iU) (hi : IsIso (subgroupMultiplication l iU))
    (hπ : l ≫ π = 𝟙 M) (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K)
    (hspan : (Disc)ᗮ = parabolicSpectrum hK rho hs hc iU l r hA hT)
    (c₀ : M ⟶ M) (hw : IsWeylConjugation p l p l w c₀)
    (hne : weylParameter l c₀ π ≠ weylParameter l (𝟙 M) π) :
    LinePlancherel (iU := iU) r hA hT hG hK rho hs hc er w := by
  obtain ⟨μM, hH, hμ⟩ := iwasawaCompatibleMeasureExistence F G P M U A p iU l a r hG hu K hK hk
  let _ := hH
  let eG := ambientParameterChart (F := F) (G := G) hG
  let nG := Module.finrank ℝ (RealCharacterParameter F G)
  let e := (spectralCoordinateProduct 1 nG).symm.trans
    ((er.prodCongr eG).trans (relativeAmbientParameterEquiv r hG))
  obtain ⟨β, hb⟩ := weight (1 + nG)
  let rep := fun b : Bool => cond b w 1
  let conj := fun b : Bool => cond b c₀ (𝟙 M)
  obtain ⟨hcj, hinj, hsur, ht⟩ := lineWeylEnumeration r hG hπ er hw hne
  obtain ⟨Mop, hop⟩ := exists_selfImaginaryOperators r hG hπ hA hT hK rho hs hc μM e β
    hu hi hr hk hμ hb rep conj hcj
  refine ⟨π, c₀, hπ, hw, hne, μM, hH, hμ, _, e, β, hb, Mop, hop, ?_⟩
  exact exists_rowTransform r hA hT hG hK rho hs hc μM e β er lineAction measurePreserving_lineAction
    Mop π hp hu hi hπ hN hr hk hspan hμ hb rep conj hcj hinj hsur ht hop

end Langlands.KazhdanPatterson.RankTwoMoments
