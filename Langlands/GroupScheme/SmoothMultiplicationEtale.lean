import Langlands.AbelianScheme.MultiplicationEtale

/-!
# Étale multiplication on smooth commutative group schemes

Let `G` be a commutative group scheme which is smooth over `S`, and let `n` be a natural number
invertible on `S`. Multiplication by `n` on `G` is étale. The argument is the chart argument used
for abelian schemes in `Langlands.AbelianScheme.MultiplicationEtale`, which uses only smoothness
of the structure morphism: on affine charts, formal étaleness reduces to unique lifting along
square-zero thickenings, which follows from smoothness of `G` and unique divisibility of
infinitesimal kernels by `n`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open Langlands.AlgebraicGeometry

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X] (n : ℕ)

/-- Multiplication on a group scheme locally of finite presentation is locally of finite
presentation, by cancellation against the structure morphism. -/
lemma multiplication_locallyOfFinitePresentation_of_lfp [LocallyOfFinitePresentation G.X.hom] :
    LocallyOfFinitePresentation (multiplication G (n : ℤ)).hom.hom.left := by
  have : LocallyOfFinitePresentation
      ((multiplication G (n : ℤ)).hom.hom.left ≫ G.X.hom) := by
    rw [Over.w]
    infer_instance
  exact locallyOfFinitePresentation_of_comp _ G.X.hom

/-- Multiplication by a natural number invertible on the base is étale on a smooth
commutative group scheme. -/
theorem multiplication_etale_of_smooth [Smooth G.X.hom] (hn : IsUnit (n : Γ(S, ⊤))) :
    Etale (multiplication G (n : ℤ)).hom.hom.left := by
  let f := (multiplication G (n : ℤ)).hom.hom
  have hLFP := multiplication_locallyOfFinitePresentation_of_lfp G n
  change Etale f.left
  rw [HasRingHomProperty.iff_exists_appLE (P := @Etale)
    (RingHom.Etale.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      (RingHom.Etale.propertyIsLocal.HoldsForLocalizationAway
        RingHom.Etale.containsIdentities)).left]
  intro x
  obtain ⟨S₀, hS₀, hxS₀, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := G.X.hom x) (U := ⊤) trivial
  have hfx : f.left x ∈ G.X.hom ⁻¹ᵁ S₀ := by
    change G.X.hom (f.left x) ∈ S₀
    rw [← Scheme.Hom.comp_apply, Over.w]
    exact hxS₀
  have h1x : (1 : G.X ⟶ G.X).left x ∈ G.X.hom ⁻¹ᵁ S₀ := by
    change G.X.hom ((1 : G.X ⟶ G.X).left x) ∈ S₀
    rw [← Scheme.Hom.comp_apply, Over.w]
    exact hxS₀
  obtain ⟨U, hU, hxU, hUS⟩ := exists_isAffineOpen_mem_and_subset hfx
  obtain ⟨W, hW, hxW, hWS⟩ := exists_isAffineOpen_mem_and_subset h1x
  obtain ⟨V, hV, hxV, hVsub⟩ := exists_isAffineOpen_mem_and_subset
    (U := f.left ⁻¹ᵁ U ⊓ (1 : G.X ⟶ G.X).left ⁻¹ᵁ W)
    (TopologicalSpace.Opens.mem_inf.mpr ⟨hxU, hxW⟩)
  have hVU : V ≤ f.left ⁻¹ᵁ U := fun v hv => (TopologicalSpace.Opens.mem_inf.mp (hVsub hv)).1
  have hVS : V ≤ G.X.hom ⁻¹ᵁ S₀ := by
    intro v hv
    have h := hUS (hVU hv)
    change G.X.hom (f.left v) ∈ S₀ at h
    change G.X.hom v ∈ S₀
    rwa [← Scheme.Hom.comp_apply, Over.w] at h
  refine ⟨⟨U, hU⟩, ⟨V, hV⟩, hxV, hVU, ?_⟩
  let cU : Chart S₀ G.X := ⟨U, hU, hUS⟩
  let cV : Chart S₀ G.X := ⟨V, hV, hVS⟩
  let cW : Chart S₀ G.X := ⟨W, hW, hWS⟩
  have hnS₀ : IsUnit (n : Γ(S, S₀)) := by
    simpa using hn.map (S.presheaf.map (homOfLE le_top).op).hom
  have : Algebra.Smooth Γ(S, S₀) cV.Ring :=
    HasRingHomProperty.appLE @Smooth G.X.hom inferInstance ⟨S₀, hS₀⟩ ⟨V, hV⟩ hVS
  have hfe := MultiplicationChart.formallyEtale hS₀ f cU cV hVU n
    (fun x => by simpa only [zpow_natCast] using points_multiplication G (n : ℤ) _ x) hnS₀ cW
    (fun v hv => (TopologicalSpace.Opens.mem_inf.mp (hVsub hv)).2)
  have hfp := HasRingHomProperty.appLE @LocallyOfFinitePresentation f.left hLFP
    ⟨U, hU⟩ ⟨V, hV⟩ hVU
  let : Algebra Γ(G.X.left, U) Γ(G.X.left, V) :=
    (f.left.appLE U V hVU).hom.toAlgebra
  change Algebra.Etale Γ(G.X.left, U) Γ(G.X.left, V)
  exact ⟨hfe, hfp⟩

end Langlands.GroupScheme
