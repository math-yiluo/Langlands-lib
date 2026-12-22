import Langlands.Endoscopy.GeometricTransfer.ArchQuotients
import Langlands.Endoscopy.GeometricTransfer.SemisimpleSupport

/-! # Archimedean support over semisimple elements -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

section Source
variable [IsAffineHom G.X.hom] (D : SourceData α) (M : Neutral D)
  (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints G)]
  [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)] (h : SourceConverges D V)

/-- Finite rational orbit support over the specified semisimple elements. -/
def sourceOver (O : Set (rationalPoints G)) : Submodule ℂ (I D M V h →L[ℂ] ℂ) :=
  (invariant D M V h).geomAt (fun x => {y | (rationalTwist α).IsConjugate ⊤ x y})
    (overSemisimple α O)

theorem sourceOver_eq {O : Set (rationalPoints G)} (R : OrbitRepresentatives α O) :
    sourceOver D M V h O = (invariant D M V h).supported (overSemisimple α O) := by
  apply ArchOrbital.geomAt_eq
  obtain ⟨s, hs, hr⟩ := R.finiteOrbits
  refine ⟨s, hs, fun x hx => ?_⟩
  obtain ⟨y, hy, he⟩ := hr x hx
  exact mem_iUnion₂.mpr ⟨y, hy, he⟩

@[simp] theorem sourceOver_empty : sourceOver D M V h ∅ = ⊥ := by
  rw [sourceOver, overSemisimple_empty]
  exact eq_bot_iff.mpr (inf_le_right.trans (invariant D M V h).supported_empty.le)

end Source

section Stable
variable [IsAffineHom H.X.hom] (S : StableData E)
  (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)]
  [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)] (k : StableConverges S W)
  (T : ∀ p : Regular φ, StableRepresentatives φ p)

/-- The auxiliary orbit support condition is imposed downstairs. -/
def auxiliaryOver (O : Set (rationalPoints H)) :
    Submodule ℂ ((upstairs S W k).Q →L[ℂ] ℂ) :=
  (upstairs S W k).geomAt (fun x => {y | (rationalTwist θ).IsConjugate ⊤ x (E.project y)})
    (E.project ⁻¹' overSemisimple θ O)

/-- Use a finite union of stable semisimple classes for the geometric stable space. -/
def stableOver (O : Set (rationalPoints H)) : Submodule ℂ (SI S W k T →L[ℂ] ℂ) :=
  (stableSpace S W k T).supported (E.project ⁻¹' overSemisimple θ O)

theorem auxiliaryOver_eq {O : Set (rationalPoints H)} (R : OrbitRepresentatives θ O) :
    auxiliaryOver S W k O = (upstairs S W k).supported (E.project ⁻¹' overSemisimple θ O) := by
  apply ArchOrbital.geomAt_eq
  obtain ⟨s, hs, hr⟩ := R.finiteOrbits
  refine ⟨s, hs, fun x hx => ?_⟩
  obtain ⟨y, hy, he⟩ := hr (E.project x) hx
  exact mem_iUnion₂.mpr ⟨y, hy, he⟩

@[simp] theorem stableOver_empty : stableOver S W k T ∅ = ⊥ := by
  rw [stableOver, overSemisimple_empty]
  exact (stableSpace S W k T).supported_empty

@[simp] theorem auxiliaryOver_empty : auxiliaryOver S W k ∅ = ⊥ := by
  rw [auxiliaryOver, overSemisimple_empty]
  exact eq_bot_iff.mpr (inf_le_right.trans (upstairs S W k).supported_empty.le)

theorem stableOver_iff (O : Set (rationalPoints H)) (d : auxiliaryOver S W k O) :
    (∀ f : (aux S W).tests, (∀ p, stable S W k T p f = 0) →
      d.val ((upstairs S W k).proj f) = 0) ↔
    ∃! e : stableOver S W k T O, e.val.comp (stabilize S W k T) = d.val :=
  supported_stable_iff S W k T _ ⟨d.val, d.property.2⟩

/-- Precomposition with stabilization as an inclusion on prescribed support. -/
def forgetStable {O : Set (rationalPoints H)} (R : OrbitRepresentatives θ O) :
    stableOver S W k T O →ₗ[ℂ] auxiliaryOver S W k O where
  toFun d := ⟨d.val.comp (stabilize S W k T), by
    rw [auxiliaryOver_eq S W k R]
    exact fun f hf => d.property f hf⟩
  map_add' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl
  map_smul' _ _ := by apply Subtype.ext; apply ContinuousLinearMap.ext; intro; rfl

theorem forgetStable_injective {O : Set (rationalPoints H)} (R : OrbitRepresentatives θ O) :
    Function.Injective (forgetStable S W k T R) := by
  intro d e he
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := stabilize_surjective S W k T y
  exact DFunLike.congr_fun (congrArg Subtype.val he) x

end Stable
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
