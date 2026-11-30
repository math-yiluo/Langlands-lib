import Langlands.AbelianScheme.TorsionFiniteEtale

/-!
# Étale torsion of smooth commutative group schemes

Let `G` be a commutative group scheme which is smooth over `S`, and let `n` be a natural number
invertible on `S`. The torsion subgroup scheme `G[n]` is étale over `S`. The argument is the
one used for abelian schemes in `Langlands.AbelianScheme.TorsionFiniteEtale`, which uses only
smoothness of the group: on affine charts, the formal étaleness criterion reduces to unique
lifting of points of `G[n]` along square-zero thickenings, which follows from smoothness of `G`
and unique divisibility of infinitesimal kernels by `n`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open Langlands.AlgebraicGeometry

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X] (n : ℕ)

/-- The torsion scheme of a group scheme locally of finite presentation is locally of finite
presentation over the base. -/
lemma torsion_locallyOfFinitePresentation_of_smooth [LocallyOfFinitePresentation G.X.hom] :
    LocallyOfFinitePresentation (torsion G (n : ℤ)).X.hom := by
  have : LocallyOfFinitePresentation (η[G.X].left ≫ G.X.hom) := by
    rw [Over.w η[G.X]]
    exact (inferInstance : LocallyOfFinitePresentation (𝟙 S))
  have : LocallyOfFiniteType G.X.hom := inferInstance
  have : LocallyOfFinitePresentation η[G.X].left :=
    locallyOfFinitePresentation_of_comp _ G.X.hom
  have : LocallyOfFinitePresentation (torsionι G (n : ℤ)).hom.hom.left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
      (torsion_isPullback_scheme G (n : ℤ)).flip this
  rw [← Over.w (torsionι G (n : ℤ)).hom.hom]
  infer_instance

/-- A point of a commutative group scheme factors through the `n`-torsion exactly when it is
killed by `n`. -/
lemma exists_torsion_lift_iff_pow {Y : Over S} (x : Y ⟶ G.X) :
    (∃ y : Y ⟶ (torsion G (n : ℤ)).X, y ≫ (torsionι G (n : ℤ)).hom.hom = x) ↔ x ^ n = 1 := by
  rw [← zpow_natCast, ← existsUnique_torsion_lift_iff G (n : ℤ) Y x]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, hy, fun y' hy' => (cancel_mono (torsionι G (n : ℤ)).hom.hom).mp
      (hy'.trans hy.symm)⟩
  · exact fun h => h.exists

/-- The torsion scheme of a smooth commutative group scheme is étale over the base when `n` is
invertible. -/
theorem torsion_etale_of_smooth [Smooth G.X.hom] (hn : IsUnit (n : Γ(S, ⊤))) :
    Etale (torsion G (n : ℤ)).X.hom := by
  have hLFP := torsion_locallyOfFinitePresentation_of_smooth G n
  rw [HasRingHomProperty.iff_exists_appLE (P := @Etale)
    (RingHom.Etale.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      (RingHom.Etale.propertyIsLocal.HoldsForLocalizationAway
        RingHom.Etale.containsIdentities)).left]
  intro x
  obtain ⟨S₀, hS₀, hxS₀, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := (torsion G (n : ℤ)).X.hom x) (U := ⊤) trivial
  have h1x : (1 : (torsion G (n : ℤ)).X ⟶ G.X).left x ∈ G.X.hom ⁻¹ᵁ S₀ := by
    change G.X.hom ((1 : (torsion G (n : ℤ)).X ⟶ G.X).left x) ∈ S₀
    rw [← Scheme.Hom.comp_apply, Over.w]
    exact hxS₀
  have hιx : (torsionι G (n : ℤ)).hom.hom.left x ∈ G.X.hom ⁻¹ᵁ S₀ := by
    change G.X.hom ((torsionι G (n : ℤ)).hom.hom.left x) ∈ S₀
    rw [← Scheme.Hom.comp_apply, Over.w]
    exact hxS₀
  obtain ⟨W, hW, hxW, hWS⟩ := exists_isAffineOpen_mem_and_subset h1x
  obtain ⟨UA, hUA, hxUA, hUAS⟩ := exists_isAffineOpen_mem_and_subset hιx
  obtain ⟨V, hV, hxV, hVsub⟩ := exists_isAffineOpen_mem_and_subset
    (U := (torsionι G (n : ℤ)).hom.hom.left ⁻¹ᵁ UA ⊓
      (1 : (torsion G (n : ℤ)).X ⟶ G.X).left ⁻¹ᵁ W)
    (TopologicalSpace.Opens.mem_inf.mpr ⟨hxUA, hxW⟩)
  have hVS : V ≤ (torsion G (n : ℤ)).X.hom ⁻¹ᵁ S₀ := by
    intro v hv
    have h := hUAS (TopologicalSpace.Opens.mem_inf.mp (hVsub hv)).1
    change G.X.hom ((torsionι G (n : ℤ)).hom.hom.left v) ∈ S₀ at h
    change (torsion G (n : ℤ)).X.hom v ∈ S₀
    rwa [← Scheme.Hom.comp_apply, Over.w] at h
  refine ⟨⟨S₀, hS₀⟩, ⟨V, hV⟩, hxV, hVS, ?_⟩
  let cV : Chart S₀ (torsion G (n : ℤ)).X := ⟨V, hV, hVS⟩
  let cA : Chart S₀ G.X := ⟨UA, hUA, hUAS⟩
  let cW : Chart S₀ G.X := ⟨W, hW, hWS⟩
  have hnS₀ : IsUnit (n : Γ(S, S₀)) := by
    simpa using hn.map (S.presheaf.map (homOfLE le_top).op).hom
  have : Algebra.Smooth Γ(S, S₀) cA.Ring :=
    HasRingHomProperty.appLE @Smooth G.X.hom inferInstance ⟨S₀, hS₀⟩ ⟨UA, hUA⟩ hUAS
  have : Algebra.FinitePresentation Γ(S, S₀) cV.Ring :=
    HasRingHomProperty.appLE @LocallyOfFinitePresentation _ hLFP ⟨S₀, hS₀⟩ ⟨V, hV⟩ hVS
  have : Algebra.FormallyEtale Γ(S, S₀) cV.Ring :=
    TorsionChart.formallyEtale hS₀ (torsionι G (n : ℤ)).hom.hom n
      (fun x => exists_torsion_lift_iff_pow G n x) hnS₀ cV cA cW
      (fun v hv => (TopologicalSpace.Opens.mem_inf.mp (hVsub hv)).1)
      (fun v hv => (TopologicalSpace.Opens.mem_inf.mp (hVsub hv)).2)
  exact (RingHom.etale_algebraMap (R := Γ(S, S₀)) (S := cV.Ring)).mpr
    ⟨inferInstance, inferInstance⟩

end Langlands.GroupScheme
