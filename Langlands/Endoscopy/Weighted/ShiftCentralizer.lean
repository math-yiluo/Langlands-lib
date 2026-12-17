import Langlands.Endoscopy.Weighted.LogGerm
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.EndomorphismFixedSubgroup
import Langlands.GroupScheme.Lie.FiniteDimensional
import Langlands.GroupScheme.Rational.ActionLieRigidity
import Langlands.GroupScheme.Rational.SemigroupIntersectionGeometry
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Equisingularity of a central translate -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted

universe u v w

variable {K : Type v} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}

/-- The neutral component of the group fixed by the automorphism of the
semisimple representative is contained in the Levi, on all tests. -/
def Equisingular (M : SubgroupFunctor G) (y : G ≅ G) : Prop :=
  ∀ (H : GroupScheme (Spec (CommRingCat.of K))) [Smooth H.X.hom] [IsAffineHom H.X.hom]
    (j : H ⟶ G), (endomorphismFixedSubgroup y.hom).IsRepresentedBy j →
      SubgroupFunctor.range (identityComponentι H ≫ j) ≤ M

variable [IsAffineHom G.X.hom]

/-- In characteristic zero the fixed subgroup has a smooth affine representative. -/
theorem exists_smooth_fixed [CharZero K] [LocallyOfFiniteType G.X.hom] (y : G ≅ G) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of K))) (j : H ⟶ G),
      (endomorphismFixedSubgroup y.hom).IsRepresentedBy j ∧ IsClosedSubgroup j ∧
      Smooth H.X.hom ∧ IsAffineHom H.X.hom := by
  obtain ⟨H, j, hrep, hj⟩ := endomorphismFixedSubgroup_isClosedRepresentable y.hom
  exact ⟨H, j, hrep, hj, affineCartierSmooth K H hj.isAffineHom hj.locallyOfFiniteType,
    hj.isAffineHom⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem range_le_of_fixed [CharZero K]
    {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom] [Smooth H.X.hom]
    [ConnectedSpace H.X.left] {M : SubgroupFunctor G} (hM : M.IsClosedRepresentable)
    {y : G ≅ G} (h : ∀ X, Lie.targetMapLinear y.hom K X = X → X ∈ tangentSubmodule M)
    (a : H ⟶ G) (ha : SubgroupFunctor.range a ≤ endomorphismFixedSubgroup y.hom) :
    SubgroupFunctor.range a ≤ M := by
  obtain ⟨L, i, hL, hi⟩ := hM
  let q := subgroupIntersectionFst a i
  have hq : IsClosedSubgroup q := isClosedSubgroup_subgroupIntersectionFst a hi
  apply SubgroupFunctor.range_le_iff_comap_eq_top.mpr
  refine eq_top_of_smooth_closed_of_tangentSubmodule_eq_top q
    (hL.comap_subgroupIntersectionFst hi a) hq
    (affineCartierSmooth K _ hq.isAffineHom hq.locallyOfFiniteType) ?_
  rw [Submodule.eq_top_iff']
  intro X
  apply h (Lie.targetMapLinear a K X)
  apply Additive.toMul.injective
  apply Subtype.ext
  exact ha _ (SubgroupFunctor.mem_range.mpr ⟨X.toMul.val, rfl⟩)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- Tangent containment suffices for the connected centralizer. -/
theorem equisingular_of_fixed [CharZero K] {M : SubgroupFunctor G} (hM : M.IsClosedRepresentable)
    {y : G ≅ G} (h : ∀ X, Lie.targetMapLinear y.hom K X = X → X ∈ tangentSubmodule M) :
    Equisingular M y := by
  intro H _ _ j hrep
  refine range_le_of_fixed hM h (identityComponentι H ≫ j) ?_
  rw [← hrep.2]
  intro T x hx
  obtain ⟨b, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  refine SubgroupFunctor.mem_range.mpr ⟨b ≫ (identityComponentι H).hom.hom, ?_⟩
  rw [Grp.comp_hom_hom, Category.assoc]

/-- Weight projections away from the Levi, for a family of adjoint automorphisms `y`
and the split central action `z`. Each projection intertwines the semisimple action,
and simultaneous vanishing detects the Lie algebra of the Levi. -/
def ShiftWeights {F : Type u} [Field F] {C : Type w} {I : Type} [Fintype I]
    (emb : F →+* K) (M : SubgroupFunctor G) (y : C → (G ≅ G)) (z : Torus F I → (G ≅ G))
    (S : Finset (I → ℤ)) : Prop :=
  ∃ P : (I → ℤ) → Module.End K (Additive (lieKernel G K)),
    (∀ X, (∀ α ∈ S, P α X = 0) → X ∈ tangentSubmodule M) ∧
    ∀ α ∈ S, (∀ c X, P α (Lie.targetMapLinear (y c).hom K X) =
      Lie.targetMapLinear (y c).hom K (P α X)) ∧
      ∀ a X, P α (Lie.targetMapLinear (z a).hom K X) = emb (eval α a : F) • P α X

/-- Near one the shifted class has the expected action up to a change of representative
preserving the Levi tangent space. Here `σ` already includes the map to the endoscopic torus. -/
def ShiftRepresentatives {F : Type u} [Field F] [TopologicalSpace F] {C : Type w} {I : Type}
    (M : SubgroupFunctor G) (y : C → (G ≅ G)) (z : Torus F I → (G ≅ G))
    (σ : Torus F I → C → C) : Prop :=
  ∀ c, ∀ᶠ a in 𝓝 (1 : Torus F I),
    ∃ e : Additive (lieKernel G K) ≃ₗ[K] Additive (lieKernel G K),
      (∀ X, e X ∈ tangentSubmodule M ↔ X ∈ tangentSubmodule M) ∧
      ∀ X, e (Lie.targetMapLinear (y (σ a c)).hom K X) =
        Lie.targetMapLinear (z a).hom K (Lie.targetMapLinear (y c).hom K (e X))

/-- Equisingularity for every sufficiently close general-position translate of a given class. -/
def ShiftCentralizerStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (K : Type v) [Field K] [CharZero K] (emb : F →+* K)
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (M : SubgroupFunctor G), M.IsClosedRepresentable →
    ∀ (C : Type w) (S : Finset (I → ℤ)) (y : C → (G ≅ G)) (z : Torus F I → (G ≅ G))
      (σ : Torus F I → C → C), ShiftWeights emb M y z S → ShiftRepresentatives M y z σ →
      ∀ c, ∀ᶠ a in 𝓝 (1 : Torus F I), (∀ α ∈ S, eval α a ≠ 1) → Equisingular M (y (σ a c))

end Langlands.Endoscopy.Weighted
