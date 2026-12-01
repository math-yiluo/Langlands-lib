import Langlands.AbelianScheme.ArtinianDeRhamChartChoice

/-! # Composition on compatible affine covers of Artinian abelian schemes -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] {I : Ideal R}

/-- The actual abelian scheme over the quotient. -/
abbrev quotientBaseChange (I : Ideal R) (A : AbelianScheme (Spec (CommRingCat.of R))) :=
  (baseChange (quotientBaseMap I)).obj A

variable {A B C : AbelianScheme (Spec (CommRingCat.of R))}
  {U : Scheme.AffineOpenCover.{u} A.X.left} {V : Scheme.AffineOpenCover.{u} B.X.left}
  {W : Scheme.AffineOpenCover.{u} C.X.left}

/-- A given map on the quotient with an assignment from the source affine
charts to the target charts containing their reduced images. -/
structure CompatibleDeRhamCharts (a : quotientBaseChange I A ⟶ quotientBaseChange I B)
    (U : Scheme.AffineOpenCover.{u} A.X.left) (V : Scheme.AffineOpenCover.{u} B.X.left) where
  index : U.I₀ → V.I₀
  le_preimage : ∀ i, quotientReductionMap A.X.hom I ⁻¹ᵁ coverOpens U i ≤
    (hom a ≫ quotientReductionMap B.X.hom I) ⁻¹ᵁ coverOpens V (index i)

namespace CompatibleDeRhamCharts

variable {a : quotientBaseChange I A ⟶ quotientBaseChange I B}
  {b : quotientBaseChange I B ⟶ quotientBaseChange I C}

/-- Compose the compatible chart assignments for a pair of reduced maps. -/
def comp (E : CompatibleDeRhamCharts a U V) (F : CompatibleDeRhamCharts b V W) :
    CompatibleDeRhamCharts (a ≫ b) U W where
  index := F.index ∘ E.index
  le_preimage i _ hx := F.le_preimage (E.index i) (E.le_preimage i hx)

/-- An affine refinement gives compatible charts for the identity reduction. -/
def ofRefinement {V : Scheme.AffineOpenCover.{u} A.X.left}
    (α : U.I₀ → V.I₀) (hα : ∀ i, coverOpens U i ≤ coverOpens V (α i)) :
    CompatibleDeRhamCharts (𝟙 (quotientBaseChange I A)) U V where
  index := α
  le_preimage i := by
    rw [hom_id, Category.id_comp]
    exact (quotientReductionMap A.X.hom I).preimage_mono (hα i)

variable [Finite U.I₀] [Finite V.I₀] [Finite W.I₀]

private lemma hom_over_spec (a : quotientBaseChange I A ⟶ quotientBaseChange I B) :
    hom a ≫ pullback.snd B.X.hom (quotientBaseMap I) = pullback.snd A.X.hom (quotientBaseMap I) :=
  (groupHom a).hom.hom.w

/-- Corrected pullback on the compatible affine covers. -/
abbrev pullbackH1 (hI : I * I = ⊥) (E : CompatibleDeRhamCharts a U V) :
    H1 B.X.hom V →ₗ[R] H1 A.X.hom U :=
  reducedSchemePullbackH1 I hI (hom a) (hom_over_spec a) E.index E.le_preimage

/-- Pullback along a composite is the composite of the two pullbacks. -/
lemma pullbackH1_comp (hI : I * I = ⊥) (E : CompatibleDeRhamCharts a U V)
    (F : CompatibleDeRhamCharts b V W) :
    (E.comp F).pullbackH1 hI = (E.pullbackH1 hI).comp (F.pullbackH1 hI) :=
  reducedSchemePullbackH1_comp I hI (hom a) (hom b) (hom_over_spec a) (hom_over_spec b)
    E.index F.index E.le_preimage F.le_preimage

omit [Finite W.I₀] in
/-- The map on compatible fixed covers is independent of the chart
assignment. -/
lemma pullbackH1_eq [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
    (hI : I * I = ⊥) (E F : CompatibleDeRhamCharts a U V) :
    E.pullbackH1 hI = F.pullbackH1 hI :=
  reducedPullbackH1_eq_of_chartChoice B V I hI A.X.hom U (hom a) (hom_over_spec a)
    E.index F.index E.le_preimage F.le_preimage

omit [Finite W.I₀] in
/-- The compatible pullback for the identity on a refinement is the
ordinary refinement map. -/
lemma pullbackH1_ofRefinement {V : Scheme.AffineOpenCover.{u} A.X.left} [Finite V.I₀]
    (hI : I * I = ⊥) (α : U.I₀ → V.I₀) (hα : ∀ i, coverOpens U i ≤ coverOpens V (α i)) :
    (ofRefinement (I := I) α hα).pullbackH1 hI =
      schemePullbackH1 (𝟙 A.X.left) (Category.id_comp A.X.hom) α
        (fun i => Scheme.Hom.id_preimage _ ▸ hα i) := by
  exact reducedRefinement_eq A U V I hI (ofRefinement (I := I) α hα).le_preimage

omit [Finite W.I₀] in
/-- Pullback on a finite affine refinement is bijective. -/
lemma pullbackH1_ofRefinement_bijective [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
    {V : Scheme.AffineOpenCover.{u} A.X.left} [Finite V.I₀] (hI : I * I = ⊥)
    (α : U.I₀ → V.I₀) (hα : ∀ i, coverOpens U i ≤ coverOpens V (α i)) :
    Function.Bijective ((ofRefinement (I := I) α hα).pullbackH1 hI) := by
  rw [pullbackH1_ofRefinement]
  exact deRhamRefinement_bijective A U V α _

omit [Finite V.I₀] [Finite W.I₀] in
/-- Pullback of the identity with unchanged charts is the identity. -/
lemma pullbackH1_identity (hI : I * I = ⊥) :
    (ofRefinement (I := I) (U := U) (V := U) id (fun _ => le_rfl)).pullbackH1 hI = LinearMap.id :=
  reducedSchemePullbackH1_id I hI id rfl _

end CompatibleDeRhamCharts

end Langlands.AbelianScheme
