import Langlands.Endoscopy.Weighted.ShiftCentralizer
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Lie.TorusCentralizer
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.Torus.WeightDecomposition

/-! # Central shifts from a split torus and geometric representatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted

universe u v w

variable {K : Type v} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] {F : Type u} [Field F] [TopologicalSpace F]
  {I : Type} [Fintype I] {C : Type w}

/-- Realization of the shifts by an actual split torus with centralizer `M`.
Character values compare the geometric sections with the original field coordinates.
The change of representative is required on the group scheme. -/
def CentralTorusShifts {K : Type v} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] {F : Type u} [Field F] [TopologicalSpace F]
    {I : Type} [Fintype I] {C : Type w}
    (emb : F →+* K) (M : SubgroupFunctor G) (y : C → (G ≅ G))
    (z : Torus F I → (G ≅ G)) (S : Finset (I → ℤ)) (σ : Torus F I → C → C) : Prop :=
  (∃ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G)
      (coord : characterLattice T ≃+ (I → ℤ))
      (t : Torus F I → (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ T.toGrp.X)),
    IsSplitTorus T.toGrp ∧ torusCentralizer i = M ∧
    (∀ χ ∈ roots i, coord χ ∈ S) ∧ (∀ c, i ≫ (y c).hom = i) ∧
    (∀ a, z a = G.innerIso (t a ≫ i.hom.hom)) ∧
    ∀ (a : Torus F I) (χ : characterLattice T),
      (Lie.characterValue (A := K) χ (GroupScheme.constantPoint T.toGrp (t a) _) : K) =
      emb (eval (coord χ) a : F)) ∧
  ∀ c, ∀ᶠ a in 𝓝 (1 : Torus F I), ∃ e : G ≅ G,
    M.comap e.hom = M ∧ (y (σ a c)).hom ≫ e.hom = e.hom ≫ (y c).hom ≫ (z a).hom

namespace CentralTorusShifts

section Projection

variable {Λ V : Type*} [DecidableEq Λ] [AddCommGroup V] [Module K V]
  (W : Λ → Submodule K V) [DirectSum.Decomposition W]

private def proj (j : Λ) : Module.End K V :=
  (W j).subtype.comp ((DirectSum.component K Λ (fun i => W i) j).comp
    (DirectSum.decomposeLinearEquiv W).toLinearMap)

private theorem proj_apply (j : Λ) (x : V) :
    proj W j x = (DirectSum.decompose W x j : V) := rfl

private theorem proj_commute (f : Module.End K V)
    (hf : ∀ j x, x ∈ W j → f x ∈ W j) (j : Λ) (x : V) :
    proj W j (f x) = f (proj W j x) := by
  suffices h : (proj W j).comp f = f.comp (proj W j) from LinearMap.congr_fun h x
  apply DirectSum.decompose_lhom_ext W
  intro i
  apply LinearMap.ext
  intro v
  change proj W j (f v) = f (proj W j v)
  rw [proj_apply, proj_apply]
  by_cases hij : i = j
  · subst i
    rw [DirectSum.decompose_of_mem_same W (hf j v v.property),
      DirectSum.decompose_of_mem_same W v.property]
  · rw [DirectSum.decompose_of_mem_ne W (hf i v v.property) hij,
      DirectSum.decompose_of_mem_ne W v.property hij, map_zero]

private theorem mem_of_proj_zero (j : Λ) (x : V)
    (h : ∀ i, i ≠ j → proj W i x = 0) : x ∈ W j := by
  let y := DirectSum.decompose W x j
  suffices hxy : x = (y : V) from hxy ▸ y.property
  apply (DirectSum.decompose W).injective
  ext i
  by_cases hij : j = i
  · subst i
    exact (DirectSum.decompose_of_mem_same W y.property).symm
  · exact (h i (Ne.symm hij)).trans (DirectSum.decompose_of_mem_ne W y.property hij).symm

private theorem proj_scalar (f : Module.End K V) (r : Λ → K)
    (hf : ∀ j x, x ∈ W j → f x = r j • x) (j : Λ) (x : V) :
    proj W j (f x) = r j • proj W j x := by
  have hm : ∀ i v, v ∈ W i → f v ∈ W i := by
    intro i v hv
    rw [hf i v hv]
    exact (W i).smul_mem _ hv
  rw [proj_commute W f hm j x]
  exact hf j _ (DirectSum.decompose W x j).property

end Projection

variable {emb : F →+* K} {M : SubgroupFunctor G} {y : C → (G ≅ G)}
  {z : Torus F I → (G ≅ G)} {S : Finset (I → ℤ)} {σ : Torus F I → C → C}

set_option backward.isDefEq.respectTransparency false in
private theorem inner_scalar {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (i : T.toGrp ⟶ G) (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ T.toGrp.X)
    (χ : characterLattice T) (X : Additive (lieKernel G K)) (hX : X ∈ weightSpace i χ) :
    Lie.targetMapLinear (G.innerIso (t ≫ i.hom.hom)).hom K X =
      (Lie.characterValue (A := K) χ (GroupScheme.constantPoint T.toGrp t _) : K) • X := by
  rw [Lie.targetMapLinear_innerIso]
  have hself : lieKernelMapLinear G (Algebra.ofId K K) X = X := by
    change Additive.ofMul (lieKernelMap G (Algebra.ofId K K) X.toMul) = X
    have hi : Algebra.ofId K K = AlgHom.id K K := Subsingleton.elim _ _
    rw [hi, lieKernelMap_id]
    rfl
  have h := hX K (GroupScheme.constantPoint T.toGrp t _)
  rw [hself] at h
  have hpt : ∀ U, GroupScheme.constantPoint T.toGrp t U ≫ i.hom.hom =
      G.constantPoint (t ≫ i.hom.hom) U := fun _ => Category.assoc _ _ _
  rw [hpt] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The nonzero adjoint weights detect all directions outside the Levi.
Both actions respect the corresponding projections. -/
theorem shiftWeights [LocallyOfFiniteType G.X.hom] (h : CentralTorusShifts emb M y z S σ) :
    ShiftWeights emb M y z S := by
  classical
  obtain ⟨T, i, coord, t, hT, hM, hS, hy, hz, ht⟩ := h.1
  let _ := hT.isAffineHom
  let _ := (isInternal_weightSpace_of_isSplitTorus K G T hT i).chooseDecomposition
  refine ⟨fun α => proj (weightSpace i) (coord.symm α), ?_, ?_⟩
  · intro X hX
    have hzero : X ∈ weightSpace i 0 := by
      apply mem_of_proj_zero (weightSpace i)
      intro χ hχ
      by_cases hbot : weightSpace i χ = ⊥
      · have hm := (DirectSum.decompose (weightSpace i) X χ).property
        exact (Submodule.mem_bot K).mp (hbot.le hm)
      · simpa only [AddEquiv.symm_apply_apply] using hX (coord χ) (hS χ ⟨hχ, hbot⟩)
    rw [← hM]
    exact Lie.mem_torusCentralizer_of_mem_weightSpace_zero i X.toMul hzero
  · intro α _
    constructor
    · intro c X
      apply proj_commute
      intro χ v hv
      have hm := lieKernelHomLinear_mem_weightSpace (y c).hom i χ hv
      rw [hy] at hm
      exact hm
    · intro a X
      have hs : ∀ χ v, v ∈ weightSpace i χ →
          Lie.targetMapLinear (z a).hom K v = emb (eval (coord χ) a : F) • v := by
        intro χ v hv
        rw [hz, inner_scalar i (t a) χ v hv, ht]
      simpa only [AddEquiv.apply_symm_apply] using
        proj_scalar (weightSpace i) (Lie.targetMapLinear (z a).hom K)
          (fun χ => emb (eval (coord χ) a : F)) hs (coord.symm α) X

set_option backward.isDefEq.respectTransparency false in
/-- Differentiating the change of representative gives the required intertwiner. -/
theorem shiftRepresentatives (h : CentralTorusShifts emb M y z S σ) :
    ShiftRepresentatives M y z σ := by
  intro c
  filter_upwards [h.2 c] with a ha
  obtain ⟨e, he, hcomm⟩ := ha
  refine ⟨Lie.targetEquiv e K, ?_, ?_⟩
  · intro X
    change X ∈ tangentSubmodule (M.comap e.hom) ↔ X ∈ tangentSubmodule M
    rw [he]
  · intro X
    have hlin := congrArg (fun f => Lie.targetMapLinear f K X) hcomm
    simpa only [Lie.targetEquiv_apply, Lie.targetMapLinear_comp, LinearMap.comp_apply] using hlin

end CentralTorusShifts

end Langlands.Endoscopy.Weighted
