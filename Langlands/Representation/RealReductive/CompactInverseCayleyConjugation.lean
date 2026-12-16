import Langlands.Representation.RealReductive.CartanConjugationParameters
import Langlands.Representation.RealReductive.CartanLeviClassGeometry
import Langlands.Representation.RealReductive.SingularCartanSupport

/-! # Compact conjugation of inverse Cayley transforms -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Filter
open scoped Classical ContDiff Manifold Topology
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {b b' t : LieSubalgebra ℝ R.lieAlgebra}

open private daggerLie_adjoint_compact isThetaStableCartan_conj_compact from
  Langlands.Representation.RealReductive.CartanLeviClassGeometry

variable {α : b →ₗ[ℝ] ℂ}

theorem IsRealCartanRoot.cartanConjForms (hα : R.IsRealCartanRoot b α)
    {g : G} (he : R.conjSubalgebra g b = b') : R.IsRealCartanRoot b' (R.cartanConjForms he α) :=
  ⟨(R.isRoot_cartanConjForms_iff he α).mpr hα.1, fun Y => hα.2 ((R.cartanConjLieEquiv he).symm Y)⟩

namespace RealCartanRootTriple
variable (P : R.RealCartanRootTriple b α) {a : R.maximalCompact}
  (he : R.conjSubalgebra (a : G) b = b')

/-- Transport a normalized real root triple by a compact conjugator. -/
def conjByCompact (a : R.maximalCompact) (he : R.conjSubalgebra (a : G) b = b') :
    R.RealCartanRootTriple b' (R.cartanConjForms he α) where
  positive := R.adjoint (a : G) P.positive
  coroot := R.cartanConjLieEquiv he P.coroot
  positive_bracket := by
    intro Y
    obtain ⟨X,rfl⟩ := show ∃ X : b, R.cartanConjLieEquiv he X = Y from
      (R.cartanConjLieEquiv he).surjective Y
    rw [R.coe_cartanConjLieEquiv, ← R.adjoint_lie, P.positive_bracket, map_smul,
      R.cartanConjForms_apply_cartanConjLieEquiv]
  negative_bracket := by
    intro Y
    obtain ⟨X,rfl⟩ := show ∃ X : b, R.cartanConjLieEquiv he X = Y from
      (R.cartanConjLieEquiv he).surjective Y
    rw [R.coe_cartanConjLieEquiv, daggerLie_adjoint_compact, ← R.adjoint_lie, P.negative_bracket,
      map_smul, R.cartanConjForms_apply_cartanConjLieEquiv]
  coroot_value := by rw [R.cartanConjForms_apply_cartanConjLieEquiv, P.coroot_value]
  bracket := by
    rw [daggerLie_adjoint_compact, ← R.adjoint_lie, P.bracket, R.coe_cartanConjLieEquiv]

theorem compactDirection_conjByCompact :
    (P.conjByCompact a he).compactDirection = R.adjoint (a : G) P.compactDirection := by
  simp only [compactDirection, conjByCompact, map_sub, daggerLie_adjoint_compact]

/-- Inverse Cayley transformation commutes with compact conjugation. -/
theorem inverseCayleyCartan_conjByCompact (hb : R.IsCartanSubalgebra b)
    (hb' : R.IsCartanSubalgebra b') :
    (P.conjByCompact a he).inverseCayleyCartan hb' =
      R.conjSubalgebra (a : G) (P.inverseCayleyCartan hb) := by
  ext X
  rw [mem_inverseCayleyCartan, P.compactDirection_conjByCompact he]
  change _ ↔ ∃ Y ∈ P.inverseCayleyCartan hb, R.adjoint (a : G) Y = X
  constructor
  · rintro ⟨Z,hZ,c,rfl⟩
    obtain ⟨Y,rfl⟩ := show ∃ Y : b, R.cartanConjLieEquiv he Y = Z from
      (R.cartanConjLieEquiv he).surjective Z
    rw [R.cartanConjForms_apply_cartanConjLieEquiv] at hZ
    exact ⟨_,(P.mem_inverseCayleyCartan hb _).mpr ⟨Y,hZ,c,rfl⟩, by
      rw [map_add, map_smul, R.coe_cartanConjLieEquiv]⟩
  · rintro ⟨Y,hY,rfl⟩
    obtain ⟨Z,hZ,c,rfl⟩ := (P.mem_inverseCayleyCartan hb Y).mp hY
    refine ⟨R.cartanConjLieEquiv he Z, by rwa [R.cartanConjForms_apply_cartanConjLieEquiv], c, ?_⟩
    rw [R.coe_cartanConjLieEquiv, map_add, map_smul]

/-- For regular class functions, it suffices to test the one-step Cartans
whose compact inverse is a single prescribed compact Cartan. -/
theorem vanishesOnRegularCartan_of_common_inverse (hb : R.IsThetaStableCartan b)
    (hα : R.IsRealCartanRoot b α) (hk : R.IsCompactCartan (P.inverseCayleyCartan hb.1))
    (ht : R.IsCompactCartan t) {θ : G → ℂ} (hi : ∀ a g, R.IsRegular g → θ (a * g * a⁻¹) = θ g)
    (hv : ∀ (c : LieSubalgebra ℝ R.lieAlgebra) (hc : R.IsThetaStableCartan c)
      {γ : c →ₗ[ℝ] ℂ}, R.IsRealCartanRoot c γ → ∀ T : R.RealCartanRootTriple c γ,
      T.inverseCayleyCartan hc.1 = t → R.VanishesOnRegularCartan c θ) :
    R.VanishesOnRegularCartan b θ := by
  obtain ⟨x,hx⟩ := R.exists_conjSubalgebra_eq_of_isCompactCartan hk ht
  let c := R.conjSubalgebra (x : G) b
  have hc : R.IsThetaStableCartan c := isThetaStableCartan_conj_compact hb x
  have he : R.conjSubalgebra (x : G) b = c := rfl
  have hT := (P.inverseCayleyCartan_conjByCompact he hb.1 hc.1).trans hx
  exact (hv c hc (hα.cartanConjForms he) (P.conjByCompact x he) hT).of_conj hi he

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
