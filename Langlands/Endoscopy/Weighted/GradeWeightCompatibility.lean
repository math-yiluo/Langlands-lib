import Langlands.Endoscopy.Weighted.GradedNilpotentRaising
import Langlands.GroupScheme.Torus.WeightDecomposition
import Langlands.GroupScheme.Torus.ActionWeightDecomposition
import Langlands.GroupScheme.Torus.CocharacterDatum
import Langlands.GroupScheme.Torus.Split
import Langlands.GroupScheme.Lie.ActionDifferential
import Langlands.GroupScheme.Lie.ActionWeights

/-!
# Grades of a tame action and weights of a fixed cocharacter

Let `a` be an action of a group `H` on an affine group `G` over a field `k`, and let `ν` be a
cocharacter of `G` whose image is fixed by `a`. This file proves that the weight components for
`ν` of a vector of a weight space of `a` in `Lie(G)` lie in the same weight space of `a`, and that
the adjoint action of a fixed point preserves the weight spaces of `a`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

set_option backward.isDefEq.respectTransparency false

section Action

variable {R : CommRingCat.{u}} {H G : GroupScheme (Spec R)} [IsAffineHom G.X.hom]
  (a : AutomorphicAction H G) {A : Type u} [CommRing A] [Algebra R A]

/-- The differential of an action at `h` commutes with the adjoint action of a point fixed by
`h`. -/
theorem differential_adjoint_of_act_eq (h : Lie.AffinePoints H A) (g : Lie.AffinePoints G A)
    (hg : a.act h g = g) (x : Additive (lieKernel G A)) :
    a.differential h (adjoint G A g x) = adjoint G A g (a.differential h x) := by
  have hc : a.act (Lie.constant H h) (Lie.constant G g) = Lie.constant G g := by
    change a.act (Lie.affineMap H (TrivSqZeroExt.inlAlgHom R A A) h)
        (Lie.affineMap G (TrivSqZeroExt.inlAlgHom R A A) g) =
      Lie.affineMap G (TrivSqZeroExt.inlAlgHom R A A) g
    rw [← a.affineAct_naturality, hg]
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [AutomorphicAction.differential_val, adjoint_val, adjoint_val,
    AutomorphicAction.differential_val, a.act_mul_right, a.act_mul_right, a.act_inv, hc]

end Action

section SplitTorus

attribute [local instance] Lie.coordinateOriginAlgebra

variable {k : Type u} [Field k] {H G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (a : AutomorphicAction H G)

/-- If the image of a split torus `i` is fixed by an action `a`, every universal adjoint
coefficient of a vector of a weight space of `a` lies in that weight space. -/
theorem universalAdjointCoefficients_mem_lieWeightSpace
    {I : Type u} [Fintype I] [DecidableEq I]
    (i : splitTorus (Spec (CommRingCat.of k)) I ⟶ G)
    (hfix : ∀ (B : Type u) [CommRing B] [Algebra k B] (h : Lie.AffinePoints H B)
      (t : Lie.AffinePoints (splitTorus (Spec (CommRingCat.of k)) I) B),
        a.act h (t ≫ i.hom.hom) = t ≫ i.hom.hom)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ H) (α : characterLattice T)
    {X : Additive (lieKernel G (CommRingCat.of k))} (hX : X ∈ a.lieWeightSpace j α)
    (m : I → ℤ) :
    splitTorus.universalAdjointCoefficients I G i X m ∈ a.lieWeightSpace j α := by
  rw [AutomorphicAction.mem_lieWeightSpace]
  intro B _ _ t
  let f := IsScalarTower.toAlgHom (CommRingCat.of k) B (AddMonoidAlgebra B (I → ℤ))
  rw [splitTorus.universalAdjointCoefficients_apply, ← Lie.kernelCoefficient_map,
    splitTorus.universalAdjoint_map, ← Lie.kernelCoefficient_differential a,
    differential_adjoint_of_act_eq a _ _ (hfix _ _ _)]
  have hw := (AutomorphicAction.mem_lieWeightSpace.mp hX) (AddMonoidAlgebra B (I → ℤ))
    (Lie.affineMap T.toGrp f t)
  have he : Lie.affineMap H f (t ≫ j.hom.hom) = Lie.affineMap T.toGrp f t ≫ j.hom.hom := by
    simp only [Lie.affineMap_apply, Category.assoc]
  rw [he, hw, map_smul, CocharacterDatum.characterValue_affineMap, Units.coe_map]
  change Lie.kernelCoefficient G B (I → ℤ) m
      (algebraMap B (AddMonoidAlgebra B (I → ℤ)) (Lie.characterValue α t : B) • _) = _
  let : Module B (Additive (lieKernel G (AddMonoidAlgebra B (I → ℤ)))) :=
    Lie.kernelCoefficientModule G B (I → ℤ)
  exact (Lie.kernelCoefficient G B (I → ℤ) m).map_smul (Lie.characterValue α t : B) _

omit [LocallyOfFiniteType G.X.hom] in
/-- The adjoint action of a point fixed by `a` over every test algebra preserves every weight space
of `a`. -/
theorem adjoint_mem_lieWeightSpace (g : Lie.AffinePoints G k)
    (hg : ∀ (B : Type u) [CommRing B] [Algebra k B] (h : Lie.AffinePoints H B),
      a.act h (Lie.affineMap G (Algebra.ofId k B) g) = Lie.affineMap G (Algebra.ofId k B) g)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ H) (α : characterLattice T)
    {v : Additive (lieKernel G k)} (hv : v ∈ a.lieWeightSpace j α) :
    adjoint G k g v ∈ a.lieWeightSpace j α := by
  rw [AutomorphicAction.mem_lieWeightSpace] at hv ⊢
  intro B _ _ t
  rw [adjoint_naturality, differential_adjoint_of_act_eq a _ _ (hg B _), hv B t, map_smul]

end SplitTorus

section Cocharacter

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The component of character `χ` of a vector of `Lie(G)` for a cocharacter `ν` of `G`, read off
from the universal adjoint coefficients of `ν` transported to the split torus of rank one. -/
def cocharacterComponent (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (χ : characterLattice (Gm (Spec (CommRingCat.of k)))) :
    Additive (lieKernel G k) →ₗ[k] Additive (lieKernel G k) :=
  (Finsupp.lapply ((characterLattice.comapIso
      (T' := splitTorus.commGroupScheme (Spec (CommRingCat.of k)) PUnit)
      (splitTorus.gmIso (Spec (CommRingCat.of k)))).symm χ)).comp
    (splitTorus.characterAdjointCoefficients k PUnit G
      ((splitTorus.gmIso (Spec (CommRingCat.of k))).inv ≫ ν))

/-- The component of character `χ` lies in the weight space of `χ`. -/
theorem cocharacterComponent_mem (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (χ : characterLattice (Gm (Spec (CommRingCat.of k)))) (X : Additive (lieKernel G k)) :
    cocharacterComponent ν χ X ∈ weightSpace ν χ := by
  have h := splitTorus.characterAdjointCoefficients_mem k PUnit G
    ((splitTorus.gmIso (Spec (CommRingCat.of k))).inv ≫ ν) X
    ((characterLattice.comapIso
      (T' := splitTorus.commGroupScheme (Spec (CommRingCat.of k)) PUnit)
      (splitTorus.gmIso (Spec (CommRingCat.of k)))).symm χ)
  rw [← weightSpace_comapIso, AddEquiv.apply_symm_apply] at h
  exact h

open Classical in
/-- On a weight space the components are those of the weight decomposition. -/
theorem cocharacterComponent_of_mem (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (χ χ₀ : characterLattice (Gm (Spec (CommRingCat.of k)))) {Y : Additive (lieKernel G k)}
    (hY : Y ∈ weightSpace ν χ₀) :
    cocharacterComponent ν χ Y = if χ₀ = χ then Y else 0 := by
  have hY' : Y ∈ weightSpace ((splitTorus.gmIso (Spec (CommRingCat.of k))).inv ≫ ν)
      ((characterLattice.comapIso
      (T' := splitTorus.commGroupScheme (Spec (CommRingCat.of k)) PUnit)
      (splitTorus.gmIso (Spec (CommRingCat.of k)))).symm χ₀) := by
    rw [← weightSpace_comapIso, AddEquiv.apply_symm_apply]
    exact hY
  simp only [cocharacterComponent, LinearMap.comp_apply, Finsupp.lapply_apply]
  rw [splitTorus.characterAdjointCoefficients_of_mem_weightSpace k PUnit G _ _ Y hY',
    Finsupp.single_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]

/-- If the image of `ν` is fixed by an action `a`, the components of a vector of a weight space of
`a` lie in that weight space. -/
theorem cocharacterComponent_mem_lieWeightSpace {H : GroupScheme (Spec (CommRingCat.of k))}
    (a : AutomorphicAction H G) (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (hfix : ∀ (B : Type u) [CommRing B] [Algebra k B] (h : Lie.AffinePoints H B)
      (t : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp B),
        a.act h (t ≫ ν.hom.hom) = t ≫ ν.hom.hom)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ H) (α : characterLattice T)
    (χ : characterLattice (Gm (Spec (CommRingCat.of k)))) {X : Additive (lieKernel G k)}
    (hX : X ∈ a.lieWeightSpace j α) :
    cocharacterComponent ν χ X ∈ a.lieWeightSpace j α := by
  simp only [cocharacterComponent, LinearMap.comp_apply, Finsupp.lapply_apply,
    splitTorus.characterAdjointCoefficients_apply]
  refine universalAdjointCoefficients_mem_lieWeightSpace a _ ?_ j α hX _
  intro B _ _ h t
  rw [Grp.comp_hom_hom, ← Category.assoc, hfix B h]

set_option maxHeartbeats 1600000 in
/-- **Leading terms in a weight space of a commuting action.** If the image of `ν` is fixed by
`a`, every vector of a weight space `V` of `a` lying in `𝔤(≥ n; ν)` has a leading term in
`V ∩ 𝔤(n; ν)`. -/
theorem exists_leading_mem_lieWeightSpace {H : GroupScheme (Spec (CommRingCat.of k))}
    (a : AutomorphicAction H G) (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (hfix : ∀ (B : Type u) [CommRing B] [Algebra k B] (h : Lie.AffinePoints H B)
      (t : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp B),
        a.act h (t ≫ ν.hom.hom) = t ≫ ν.hom.hom)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ H) (α : characterLattice T)
    (n : ℤ) {v : Additive (lieKernel G k)}
    (hv : v ∈ a.lieWeightSpace j α ⊓ weightAtLeast ν n) :
    ∃ r ∈ a.lieWeightSpace j α ⊓ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) n),
      v - r ∈ weightAtLeast ν (n + 1) := by
  let π := cocharacterComponent ν (Gm.powerHom (Spec (CommRingCat.of k)) n)
  refine ⟨π v, ⟨cocharacterComponent_mem_lieWeightSpace a ν hfix j α _ hv.1,
    cocharacterComponent_mem ν _ v⟩, ?_⟩
  have hle : weightAtLeast ν n ≤ (weightAtLeast ν (n + 1)).comap (LinearMap.id - π) := by
    refine iSup₂_le fun i hi y hy => ?_
    simp only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply]
    rw [cocharacterComponent_of_mem ν _ _ hy]
    by_cases h : i = n
    · subst h
      simp
    · have hne : Gm.powerHom (Spec (CommRingCat.of k)) i ≠
          Gm.powerHom (Spec (CommRingCat.of k)) n := fun e => h (Gm.powerHom_injective k e)
      simp only [hne, ↓reduceIte, sub_zero]
      exact (le_iSup₂ (f := fun i (_ : n + 1 ≤ i) =>
        weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) i)) i (by omega)) hy
  exact hle hv.2

end Cocharacter

/-- A point of a group representing the fixed points of an action is fixed by the action. -/
theorem act_comp_eq_of_isRepresentedBy {R : CommRingCat.{u}} {H G C : GroupScheme (Spec R)}
    (a : AutomorphicAction H G) {j : C ⟶ G} (hj : a.fixedSubgroup.IsRepresentedBy j)
    {T : Over (Spec R)} (h : T ⟶ H.X) (c : T ⟶ C.X) :
    a.act h (c ≫ j.hom.hom) = c ≫ j.hom.hom := by
  have hm : c ≫ j.hom.hom ∈ a.fixedSubgroup.carrier T := by
    rw [← hj.2]
    exact SubgroupFunctor.mem_range.mpr ⟨c, rfl⟩
  simpa only [Category.id_comp] using hm T (𝟙 T) h

end Langlands.Endoscopy.Weighted.GradedNilpotent
