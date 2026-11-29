import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Langlands.AbelianScheme.TorsionFiniteEtale

/-! # Formally étale charts, étale morphisms and flatness -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Scheme

variable {X Y : AlgebraicGeometry.Scheme.{u}}

/-- On affine opens, the ring map of an étale morphism is formally étale. -/
lemma appLE_formallyEtale_of_etale (f : X ⟶ Y) [Etale f] {U : Y.Opens} {V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) :
    (f.appLE U V e).hom.FormallyEtale :=
  @Algebra.Etale.formallyEtale _ _ _ _ _ (f.etale_appLE hU hV e)

/-- On affine opens, the ring map of an open immersion is formally étale. -/
lemma appLE_formallyEtale_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] {U : Y.Opens}
    {V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) :
    (f.appLE U V e).hom.FormallyEtale :=
  appLE_formallyEtale_of_etale f hU hV e

/-- On affine opens, the ring map of a smooth morphism is formally smooth. -/
lemma appLE_formallySmooth_of_smooth (f : X ⟶ Y) [Smooth f] {U : Y.Opens} {V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) :
    (f.appLE U V e).hom.FormallySmooth :=
  (f.smooth_appLE hU hV e).formallySmooth

/-- Localization maps away from an element are étale ring homomorphisms. -/
lemma ringHom_etale_holdsForLocalizationAway :
    RingHom.HoldsForLocalizationAway RingHom.Etale := by
  intro R S _ _ _ r _
  rw [RingHom.etale_algebraMap]
  exact Algebra.Etale.of_isLocalizationAway r

/-- A morphism `φ : X ⟶ Y` over `T`, with `X` locally of finite presentation and `Y` locally of
finite type over `T`, is étale if every point of `X` lies in an affine open `G` mapping into an
affine open `D` of `Y` such that `Γ(Y, D) → Γ(X, G)` is formally étale. -/
theorem etale_of_formallyEtale_appLE {T : AlgebraicGeometry.Scheme.{u}} (φ : X ⟶ Y)
    (fX : X ⟶ T) (fY : Y ⟶ T) (w : φ ≫ fY = fX) [LocallyOfFinitePresentation fX]
    [LocallyOfFiniteType fY]
    (H : ∀ x : X, ∃ (D : Y.Opens) (G : X.Opens) (_ : IsAffineOpen D) (_ : IsAffineOpen G)
      (_ : x ∈ G) (h : G ≤ φ ⁻¹ᵁ D), (φ.appLE D G h).hom.FormallyEtale) :
    Etale φ := by
  have : LocallyOfFinitePresentation (φ ≫ fY) := by rw [w]; infer_instance
  have : LocallyOfFinitePresentation φ :=
    Langlands.AlgebraicGeometry.locallyOfFinitePresentation_of_comp φ fY
  rw [HasRingHomProperty.iff_exists_appLE (P := @Etale)
    (RingHom.Etale.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      ringHom_etale_holdsForLocalizationAway).1]
  intro x
  obtain ⟨D, G, hD, hG, hx, h, hfe⟩ := H x
  refine ⟨⟨D, hD⟩, ⟨G, hG⟩, hx, h, ?_⟩
  have hfp : (φ.appLE D G h).hom.FinitePresentation := φ.finitePresentation_appLE hD hG h
  exact @Algebra.Etale.mk _ _ _ _ (φ.appLE D G h).hom.toAlgebra hfe hfp

/-- Under the hypotheses of `etale_of_formallyEtale_appLE`, the morphism `φ` is flat. -/
theorem flat_of_formallyEtale_appLE {T : AlgebraicGeometry.Scheme.{u}} (φ : X ⟶ Y)
    (fX : X ⟶ T) (fY : Y ⟶ T) (w : φ ≫ fY = fX) [LocallyOfFinitePresentation fX]
    [LocallyOfFiniteType fY]
    (H : ∀ x : X, ∃ (D : Y.Opens) (G : X.Opens) (_ : IsAffineOpen D) (_ : IsAffineOpen G)
      (_ : x ∈ G) (h : G ≤ φ ⁻¹ᵁ D), (φ.appLE D G h).hom.FormallyEtale) :
    Flat φ := by
  have := etale_of_formallyEtale_appLE φ fX fY w H
  infer_instance

/-- A morphism `φ : X ⟶ Y` has formally étale affine charts if every point of `X` lies in an
affine open `G` mapping into an affine open `D` of `Y` such that the ring map
`Γ(Y, D) → Γ(X, G)` is formally étale. This is the hypothesis of
`etale_of_formallyEtale_appLE`. -/
def HasFormallyEtaleAffineCharts (φ : X ⟶ Y) : Prop :=
  ∀ x : X, ∃ (D : Y.Opens) (G : X.Opens) (_ : IsAffineOpen D) (_ : IsAffineOpen G)
    (_ : x ∈ G) (h : G ≤ φ ⁻¹ᵁ D), (φ.appLE D G h).hom.FormallyEtale

/-- An étale morphism has formally étale affine charts. -/
lemma hasFormallyEtaleAffineCharts_of_etale (φ : X ⟶ Y) [Etale φ] :
    HasFormallyEtaleAffineCharts φ := by
  intro x
  obtain ⟨D, hD, hφx, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top (φ x))
  obtain ⟨G, hG, hx, h⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ φ ⁻¹ᵁ D from hφx)
  exact ⟨D, G, hD, hG, hx, h, appLE_formallyEtale_of_etale φ hD hG h⟩

/-- `etale_of_formallyEtale_appLE` stated with `HasFormallyEtaleAffineCharts`. -/
theorem etale_of_hasFormallyEtaleAffineCharts {T : AlgebraicGeometry.Scheme.{u}} (φ : X ⟶ Y)
    (fX : X ⟶ T) (fY : Y ⟶ T) (w : φ ≫ fY = fX) [LocallyOfFinitePresentation fX]
    [LocallyOfFiniteType fY] (H : HasFormallyEtaleAffineCharts φ) : Etale φ :=
  etale_of_formallyEtale_appLE φ fX fY w H

/-- Over a base `T` with `fX` locally of finite presentation and `fY` locally of finite type,
`φ` is étale exactly when it has formally étale affine charts. -/
theorem etale_iff_hasFormallyEtaleAffineCharts {T : AlgebraicGeometry.Scheme.{u}} (φ : X ⟶ Y)
    (fX : X ⟶ T) (fY : Y ⟶ T) (w : φ ≫ fY = fX) [LocallyOfFinitePresentation fX]
    [LocallyOfFiniteType fY] : Etale φ ↔ HasFormallyEtaleAffineCharts φ :=
  ⟨fun _ => hasFormallyEtaleAffineCharts_of_etale φ,
    etale_of_hasFormallyEtaleAffineCharts φ fX fY w⟩

/-- `flat_of_formallyEtale_appLE` stated with `HasFormallyEtaleAffineCharts`. -/
theorem flat_of_hasFormallyEtaleAffineCharts {T : AlgebraicGeometry.Scheme.{u}} (φ : X ⟶ Y)
    (fX : X ⟶ T) (fY : Y ⟶ T) (w : φ ≫ fY = fX) [LocallyOfFinitePresentation fX]
    [LocallyOfFiniteType fY] (H : HasFormallyEtaleAffineCharts φ) : Flat φ :=
  flat_of_formallyEtale_appLE φ fX fY w H

end Langlands.Scheme
