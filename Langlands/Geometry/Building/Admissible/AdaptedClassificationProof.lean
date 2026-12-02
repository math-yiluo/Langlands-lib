import Langlands.Geometry.Building.Admissible.AdaptedClassificationStatement
import Langlands.Geometry.Building.Admissible.AdaptedEmbeddingProof
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.Rational.PositiveLeviCentralizer
import Langlands.GroupScheme.Rational.SplitTorusCentralizerReductiveProof
import Langlands.GroupScheme.Torus.CentralizerSmooth

/-! # Proof of KP Proposition 14.6.2 -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

open ValuationBuildingData

section

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- An admissible map pairs each point with its image in the adapted sense. -/
private theorem isAdaptedPair_of_isAdmissibleEnlargedMap
    (B : ValuationBuildingData G) (B' : ValuationBuildingData H)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {aG : A.toGrp ⟶ G}
    (haG : IsSplitComponent aG) (hsurj : Function.Surjective B.enlargedTranslation)
    {e : G ⟶ H} {θ : B.EnlargedBuilding → B'.EnlargedBuilding}
    (hθ : IsAdmissibleEnlargedMap B B' e θ) (x : B.EnlargedBuilding) :
    IsAdaptedPair B B' e aG x (θ x) := by
  have adaptedChart (g : rationalPoints G) (x₀ : B.EnlargedApartment)
      (hx : B.enlargedTranslatedApartmentMap g x₀ = x) :
      ∃ (h : rationalPoints H) (φ : B.S ⟶ B'.S) (y₀ : B'.EnlargedApartment),
        B'.enlargedTranslatedApartmentMap h y₀ = θ x ∧
          IsAdaptedChart B B' e g x₀ h φ y₀ := by
    obtain ⟨h, φ, hφ, a, ha, hav⟩ := hθ.apartment g
    have htranslate (v : V B.S) :
        θ (B.enlargedTranslatedApartmentMap g (B.enlargedTranslation v +ᵥ x₀)) =
          B'.enlargedChartTranslate h φ (a x₀) v := by
      rw [ha, hav]
      rfl
    have hnormalizer (n : normalizerPoints B.i) (z : B.EnlargedApartment) :
        (g * (n : rationalPoints G) * g⁻¹) • B.enlargedTranslatedApartmentMap g z =
          B.enlargedTranslatedApartmentMap g (n • z) := by
      rw [enlargedTranslatedApartmentMap, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one,
        mul_smul, B.normalizer_smul_enlargedApartmentMap]
      rfl
    refine ⟨h, φ, a x₀, by rw [← ha, hx], ⟨hφ, ?_, ?_, ?_⟩⟩
    · intro n
      obtain ⟨w, hw⟩ := hsurj ((n • x₀) -ᵥ x₀)
      have heq : B.enlargedTranslation w +ᵥ x₀ = n • x₀ := by rw [hw, vsub_vadd]
      refine ⟨w, ?_⟩
      rw [← ha x₀, ← htranslate w, ← hθ.map_smul, hnormalizer, heq]
    · intro n v w hn
      rw [← htranslate v, ← htranslate w, ← hθ.map_smul, hnormalizer, hn]
    · intro v k hk
      change k • B.enlargedTranslatedApartmentMap g (B.enlargedTranslation v +ᵥ x₀) = _ at hk
      change rationalPoints.map e k • B'.enlargedChartTranslate h φ (a x₀) v = _
      rw [← htranslate v, ← hθ.map_smul, hk]
  refine ⟨?_, adaptedChart⟩
  obtain ⟨g, z, hz⟩ := B.exists_smul_apartmentMap x.1
  let x₀ : B.EnlargedApartment := (z, g⁻¹ • x.2)
  have hx : B.enlargedTranslatedApartmentMap g x₀ = x :=
    Prod.ext hz (smul_inv_smul g x.2)
  obtain ⟨h, φ, y₀, hy, hchart⟩ := adaptedChart g x₀ hx
  obtain ⟨ψ, hψ, -, -⟩ := haG.exists_commFactor_of_isMaximalSplitTorus B.isMaximalSplitTorus
  have hφ := hchart.isChartTorusMap
  unfold IsChartTorusMap at hφ
  refine ⟨h, ψ ≫ φ, ?_, ?_⟩
  · change aG ≫ e = (CommGroupScheme.groupHom ψ ≫ CommGroupScheme.groupHom φ) ≫
      B'.i ≫ (H.innerIso h).hom
    rw [Category.assoc, ← hφ, ← Category.assoc, hψ, ← Category.assoc,
      haG.isCentralSplitTorus.isCentral.comp_innerIso_hom]
  · rw [← B'.range_enlargedTranslatedApartmentMap]
    exact ⟨y₀, hy⟩

end

/-- KP Proposition 14.6.2 for the buildings of a valid building assignment. -/
theorem adaptedEmbeddingComparison : AdaptedEmbeddingComparisonStatement.{u} := by
  intro 𝔅 h𝔅 F _ _ _ _ G H _ _ hG hH e he A aG haG
  dsimp only
  constructor
  · intro x₁ x₂ y₁ y₂ θ₁ θ₂ hAdapt₁ hAdapt₂ hθ₁ hx₁ hθ₂ hx₂ g x₀ v h φ y₀ hg hg' hφ hh
    have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
    have ha := haG.isCentralSplitTorus.isSplitSubtorus
    have hae : IsSplitSubtorus (aG ≫ e) := ⟨ha.1, ha.2.comp he⟩
    obtain ⟨M, m, -, -, hm⟩ := torusCentralizer_hasSmoothClosedRepresentative
      (aG ≫ e) hae hH.smooth
    have hM := splitTorusCentralizerReductive F H hH A (aG ≫ e) ha.1 M m hm
    have : IsAffineHom M.X.hom := hM.isAffineHom
    have heM := IsCentral.range_le_torusCentralizer_comp aG haG.isCentralSplitTorus.isCentral e
    have hE := adaptedEmbedding 𝔅 h𝔅 F G H M hG hH hM e he A aG haG m hm
      (hm.factorHom e heM) (hm.factorHom_comp e heM)
    have heval := (hE x₁ y₁ hAdapt₁).2 θ₁ hθ₁ hx₁ |>.1 g x₀ h φ y₀ hg hφ hh v
    rw [hg'] at heval
    constructor
    · intro hEq
      rw [hEq, hx₂] at heval
      exact heval
    · intro hy
      obtain ⟨θ, -, huniq⟩ := (hE x₂ y₂ hAdapt₂).1
      exact (huniq θ₁ ⟨hθ₁, heval.trans hy.symm⟩).trans (huniq θ₂ ⟨hθ₂, hx₂⟩).symm
  · intro θ hθ x
    exact isAdaptedPair_of_isAdmissibleEnlargedMap _ _ haG
      (enlargedTranslation_bijective _ (h𝔅 F G hG).affineStructure).2 hθ x

end Langlands.Geometry.Building
