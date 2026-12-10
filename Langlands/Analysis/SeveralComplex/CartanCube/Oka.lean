import Langlands.Analysis.SeveralComplex.CartanCube.TransportCoherent
import Langlands.Analysis.SeveralComplex.CartanCube.GlobalChart
import Langlands.Analysis.SeveralComplex.CartanCube.Coherence
import Langlands.Cohomology.ArtinComparison.HolomorphicStructureCoherence

/-! # Oka's coherence theorem for the holomorphic functions on `ℂ^σ`

If a smooth affine complex scheme `P` has a polynomial ring as its ring of global functions,
the polynomial coordinates form a global holomorphic chart (`holChartOfPoly`). Transporting the
coherence of the structure sheaf of `P` along this chart gives Oka's property for the holomorphic
functions on `ℂ^σ` (`okaProperty_of_poly`). -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace CategoryTheory Opposite
open Langlands.Cohomology.ArtinComparison _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology

section Generic

variable {X : Type} [TopologicalSpace X] {𝒪 : HolStructure X}

/-- Relations among sections are unchanged by a morphism which is injective on sections. -/
theorem relSub_eq_of_hom {F G : CSheaf 𝒪} (e : F.Hom G) (he : ∀ V, Function.Injective (e.app V))
    {U : Opens X} {m : ℕ} (ν : Fin m → F.M U) :
    relSub F ν = relSub G (fun i => e.app U (ν i)) := by
  funext V
  ext a
  change (∀ (W : Opens X) (hWV : W ≤ V) (hWU : W ≤ U),
      ∑ i, 𝒪.resAlg hWV (a i) • F.res hWU (ν i) = 0) ↔
    ∀ (W : Opens X) (hWV : W ≤ V) (hWU : W ≤ U),
      ∑ i, 𝒪.resAlg hWV (a i) • G.res hWU (e.app U (ν i)) = 0
  refine forall_congr' fun W => forall_congr' fun hWV => forall_congr' fun hWU => ?_
  have h : ∑ i, 𝒪.resAlg hWV (a i) • G.res hWU (e.app U (ν i)) =
      e.app W (∑ i, 𝒪.resAlg hWV (a i) • F.res hWU (ν i)) := by
    simp only [map_sum, map_smul, e.naturality]
  rw [h]
  exact ⟨fun h0 => by rw [h0, map_zero], fun h0 => he W (h0.trans (map_zero _).symm)⟩

/-- The relation sheaves of sections and of their images under a morphism which is injective on
sections coincide. -/
theorem rel_eq_of_hom {F G : CSheaf 𝒪} (e : F.Hom G) (he : ∀ V, Function.Injective (e.app V))
    {U : Opens X} {m : ℕ} (ν : Fin m → F.M U) :
    rel F ν = rel G (fun i => e.app U (ν i)) :=
  CSheaf.sub_congr _ (relSub_eq_of_hom e he ν) _ _ _ _

end Generic

variable {P : Over (Spec (.of ℂ))} [IsAffine P.left] {σ : Type} [Fintype σ]
  (Φ : MvPolynomial σ ℂ ≃ₐ[ℂ] AffineCoordinateRing ℂ P)

/-- Holomorphic functions on open subsets of `ℂ^σ`, transported along the polynomial chart, as
sections of the transported structure sheaf. -/
def unitHom : (free (stdHol (σ → ℂ)) 1).Hom
    ((holChartOfPoly Φ).T (SheafOfModules.unit (holR P))) where
  app V :=
    { toFun := fun a => (holChartOfPoly Φ).ρR V (a 0)
      map_add' := fun a b => map_add ((holChartOfPoly Φ).ρR V) (a 0) (b 0)
      map_smul' := fun b a => map_mul ((holChartOfPoly Φ).ρR V) b (a 0) }
  naturality _ _ := rfl

theorem unitHom_injective (V : Opens (σ → ℂ)) : Function.Injective ((unitHom Φ).app V) := by
  intro a b hab
  funext i
  fin_cases i
  exact ((holChartOfPoly Φ).ρ_bijective (V := V) le_top).1 hab

/-- Oka's coherence theorem for `ℂ^σ`, from the coherence of the structure sheaf of a smooth
affine complex scheme whose global functions form the polynomial ring in `σ`. -/
theorem okaProperty_of_poly (Φ : MvPolynomial σ ℂ ≃ₐ[ℂ] AffineCoordinateRing ℂ P)
    [Smooth P.hom] : OkaProperty (stdHol (σ → ℂ)) := by
  have : (SheafOfModules.unit (holR P)).IsCoherent :=
    isCoherent_complexHolomorphicStructure_of_smooth
  intro U k f
  rw [rel_eq_of_hom (unitHom Φ) (unitHom_injective Φ) f]
  exact (HolChart.coherent_T (holChartOfPoly Φ) (M := SheafOfModules.unit (holR P))).2 U le_top k _

end Langlands.Analysis.SeveralComplex.CartanCube
