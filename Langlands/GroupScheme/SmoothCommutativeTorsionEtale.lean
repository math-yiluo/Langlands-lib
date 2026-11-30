import Langlands.AbelianScheme.TorsionFiniteEtale

/-! # Étale torsion of a smooth commutative group scheme -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open Langlands.AlgebraicGeometry

/-- Invertible-order torsion in a smooth commutative group scheme is étale. -/
theorem torsion_etale_of_smooth_commGroupScheme {S : Scheme.{u}} (G : CommGroupScheme S)
    [Smooth G.X.hom] (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) :
    Etale (torsion G.toGrp (n : ℤ)).X.hom := by
  let T := torsion G.toGrp (n : ℤ)
  let j : T.X ⟶ G.X := (torsionι G.toGrp (n : ℤ)).hom.hom
  have hT : LocallyOfFinitePresentation T.X.hom := by
    have : LocallyOfFinitePresentation (η[G.X].left ≫ G.X.hom) := by
      rw [Over.w η[G.X]]
      exact (inferInstance : LocallyOfFinitePresentation (𝟙 S))
    have hUnit := locallyOfFinitePresentation_of_comp η[G.X].left G.X.hom
    have : LocallyOfFinitePresentation j.left :=
      MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
        (torsion_isPullback_scheme G.toGrp (n : ℤ)).flip hUnit
    rw [← Over.w j]
    infer_instance
  have htors {Y : Over S} (x : Y ⟶ G.X) :
      (∃ y : Y ⟶ T.X, y ≫ j = x) ↔ x ^ n = 1 := by
    rw [← zpow_natCast, ← existsUnique_torsion_lift_iff G.toGrp (n : ℤ) Y x]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, hy, fun y' hy' => (cancel_mono j).mp (hy'.trans hy.symm)⟩
    · exact fun h => h.exists
  change Etale T.X.hom
  rw [HasRingHomProperty.iff_exists_appLE (P := @Etale)
    (RingHom.Etale.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      (RingHom.Etale.propertyIsLocal.HoldsForLocalizationAway
        RingHom.Etale.containsIdentities)).left]
  intro x
  obtain ⟨S₀, hS₀, hxS₀, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := T.X.hom x) (U := ⊤) trivial
  have hOver (a : T.X ⟶ G.X) : a.left x ∈ G.X.hom ⁻¹ᵁ S₀ := by
    change G.X.hom (a.left x) ∈ S₀
    rw [← Scheme.Hom.comp_apply, Over.w]
    exact hxS₀
  obtain ⟨W, hW, hxW, hWS⟩ := exists_isAffineOpen_mem_and_subset (hOver 1)
  obtain ⟨U, hU, hxU, hUS⟩ := exists_isAffineOpen_mem_and_subset (hOver j)
  obtain ⟨V, hV, hxV, hVsub⟩ := exists_isAffineOpen_mem_and_subset
    (U := j.left ⁻¹ᵁ U ⊓ (1 : T.X ⟶ G.X).left ⁻¹ᵁ W)
    (TopologicalSpace.Opens.mem_inf.mpr ⟨hxU, hxW⟩)
  have hVU : V ≤ j.left ⁻¹ᵁ U := hVsub.trans inf_le_left
  have hVW : V ≤ (1 : T.X ⟶ G.X).left ⁻¹ᵁ W := hVsub.trans inf_le_right
  have hVS : V ≤ T.X.hom ⁻¹ᵁ S₀ := by
    intro v hv
    have h := hUS (hVU hv)
    change G.X.hom (j.left v) ∈ S₀ at h
    change T.X.hom v ∈ S₀
    rwa [← Scheme.Hom.comp_apply, Over.w] at h
  refine ⟨⟨S₀, hS₀⟩, ⟨V, hV⟩, hxV, hVS, ?_⟩
  let cV : Chart S₀ T.X := ⟨V, hV, hVS⟩
  let cU : Chart S₀ G.X := ⟨U, hU, hUS⟩
  let cW : Chart S₀ G.X := ⟨W, hW, hWS⟩
  have hnS₀ : IsUnit (n : Γ(S, S₀)) := by
    simpa using hn.map (S.presheaf.map (homOfLE le_top).op).hom
  let : Algebra.Smooth Γ(S, S₀) cU.Ring :=
    HasRingHomProperty.appLE @Smooth G.X.hom inferInstance ⟨S₀, hS₀⟩ ⟨U, hU⟩ hUS
  let : Algebra.FinitePresentation Γ(S, S₀) cV.Ring :=
    HasRingHomProperty.appLE @LocallyOfFinitePresentation _ hT ⟨S₀, hS₀⟩ ⟨V, hV⟩ hVS
  let : Algebra.FormallyEtale Γ(S, S₀) cV.Ring :=
    TorsionChart.formallyEtale hS₀ j n htors hnS₀ cV cU cW hVU hVW
  exact (RingHom.etale_algebraMap (R := Γ(S, S₀)) (S := cV.Ring)).mpr
    ⟨inferInstance, inferInstance⟩

end Langlands.GroupScheme
