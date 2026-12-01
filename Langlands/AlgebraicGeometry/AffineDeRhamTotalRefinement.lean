import Langlands.AlgebraicGeometry.AffineDeRhamBicomplex
import Langlands.Cohomology.ModuleComplex.TotalCochainFlip

/-! # Refinement on the Čech–de Rham total complex -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open AlgebraicTopology Langlands.Cohomology Langlands.Cohomology.ModuleComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

local notation "up" => ComplexShape.up ℕ

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (U V : Scheme.AffineOpenCover.{u} X)
  (β : V.I₀ → U.I₀) (hβ : ∀ i, coverOpens V i ≤ coverOpens U (β i))

include hβ in
/-- A tuple intersection of the refining cover is contained in the
intersection of the assigned original charts. -/
lemma inter_le_affineCoverRefinement {n : ℕ} (s : Fin n → V.I₀) :
    Cech.inter (coverOpens V) s ≤ Cech.inter (coverOpens U) (β ∘ s) :=
  le_iInf fun i => (Cech.inter_le_apply s i).trans (hβ (s i))

private def cosimplicialRefinement (F : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) :
    (moduleCechCosimplicial (coverOpens U)).obj F ⟶
      (moduleCechCosimplicial (coverOpens V)).obj F where
  app n := ModuleCat.ofHom (LinearMap.pi fun s =>
    (Cech.restrictModule F (inter_le_affineCoverRefinement U V β hβ s)).comp (LinearMap.proj (β ∘ s)))
  naturality {_ _} θ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s
    exact (Cech.restrictModule_restrictModule F _ _ _).trans
      (Cech.restrictModule_restrictModule F _ _ _).symm

private def cosimplicialRefinementNat :
    moduleCechCosimplicial (R := R) (coverOpens U) ⟶ moduleCechCosimplicial (coverOpens V) where
  app F := cosimplicialRefinement U V β hβ F
  naturality {_ _} η := by
    apply NatTrans.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext s
    exact (ConcreteCategory.congr_hom
      (η.naturality (homOfLE (inter_le_affineCoverRefinement U V β hβ s)).op) (x (β ∘ s))).symm

/-- Refinement of Čech cochains is natural in the module presheaf. -/
def moduleCechRefinement : moduleCechComplex (R := R) U ⟶ moduleCechComplex V :=
  Functor.whiskerRight (cosimplicialRefinementNat U V β hβ) (alternatingCofaceMapComplex _)

lemma moduleCechRefinement_f_apply (F : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R) (p : ℕ)
    (x : Cochains U F p) (s : Fin (p + 1) → V.I₀) :
    ((moduleCechRefinement U V β hβ).app F).f p x s =
      Cech.restrictModule F (inter_le_affineCoverRefinement U V β hβ s) (x (β ∘ s)) := rfl

variable (f : X ⟶ Spec (CommRingCat.of R))

/-- Refinement in each form degree induces the Čech–de Rham total map. -/
def exteriorCechRefinement : exteriorCechTotal f U ⟶ exteriorCechTotal f V :=
  (HomologicalComplex₂.totalFunctor _ _ _ up).map
    ((HomologicalComplex₂.flipFunctor _ up up).map
      ((NatTrans.mapHomologicalComplex (moduleCechRefinement U V β hβ) up).app
        (exteriorPresheafComplex f)))

/-- If refinement induces the cohomology comparison through degree two
in each form degree, it also induces the total degree-two comparison. -/
theorem quasiIsoAt_two_exteriorCechRefinement
    (h : ∀ n p, p ≤ 2 →
      QuasiIsoAt ((moduleCechRefinement U V β hβ).app (exteriorForms f n)) p) :
    QuasiIsoAt (exteriorCechRefinement U V β hβ f) 2 :=
  quasiIsoAt_two_totalMap_of_rows _ h

end Langlands.AlgebraicGeometry.AffineCechDeRham
