import Langlands.Endoscopy.Weighted.OriginCoreIwasawa
import Langlands.Endoscopy.Weighted.OriginAdjointPolynomial
import Langlands.Endoscopy.Weighted.AdjointUnipotentExpansionProof
import Langlands.Endoscopy.Weighted.FacetSplitCocharacterWeights

/-! # Geometric unipotent actions on the chart filtration -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo
open scoped CategoryTheory.MonObj GeometricLie RationalLie Langlands.GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} (C : Chart R P)

local notation "K" => SeparableClosure F
local notation "Gₛ" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) C.G
local notation "V" => Additive (lieKernel C.G K)
local notation "W" => Additive (lieKernel Gₛ K)
local notation "power" => Gm.powerHom (Spec (CommRingCat.of K))
attribute [local instance] affineBaseChange rootsFinite

local instance smoothBaseChange : Smooth (Gₛ).X.hom := by
  change Smooth (Limits.pullback.snd C.G.X.hom (algebraBaseMap F K))
  infer_instance

/-- Lie algebra transport from the pinned group over the separable closure to
the geometric chart, using the same conjugator as `atChart`. -/
def atChartLie : W ≃ₗ[K] V where
  toFun Y := adjoint C.G K C.g (Lie.kernelBaseChangeLinearEquiv F K C.G K Y)
  invFun X := (Lie.kernelBaseChangeLinearEquiv F K C.G K).symm (adjoint C.G K C.g⁻¹ X)
  left_inv Y := by
    dsimp only
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
      LinearEquiv.symm_apply_apply]
  right_inv X := by
    dsimp only
    rw [LinearEquiv.apply_symm_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, Module.End.one_apply]
  map_add' X Y := by rw [map_add, map_add]
  map_smul' a X := by
    rw [map_smul, map_smul]
    rfl

theorem atChartLie_smul (u : rationalPoints Gₛ) (Y : W) :
    C.atChartLie (u • Y) = adjoint C.G K (C.atChart u) (C.atChartLie Y) := by
  let h := AffineWeil.sectionsCoeffEquiv K Gₛ u
  let g := Lie.affineBaseChangeEquiv F K C.G K h
  let L := Lie.kernelBaseChangeLinearEquiv F K C.G K
  change adjoint C.G K C.g (L (adjoint Gₛ K h Y)) =
    adjoint C.G K (C.g * g * C.g⁻¹) (adjoint C.G K C.g (L Y))
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
  unfold L g
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint, map_mul, Module.End.mul_apply]

variable (ν : cocharacterLattice C.p.toSplitPinning.torus)
local notation "φ" => (CommGroupScheme.groupHom ν ≫ C.p.toSplitPinning.inclusion)

/-- The integer degree of a chart character under a cocharacter of the pinned torus. -/
def pairedDegree : D.X →ₗ[ℤ] ℤ :=
  (latticePairing C.p.toSplitPinning.torus).flip ν ∘ₗ C.L.weight.toLinearMap

private theorem atChartLie_toral (T : ToralPoint D K) :
    C.atChartLie.symm (C.expand (T, 0)) ∈ weightSpace φ (power 0) := by
  obtain ⟨ξ, -, hξ⟩ := C.toral T
  change C.expand (T, 0) = C.atChartLie (toralVector C.p.toSplitPinning ξ) at hξ
  rw [hξ, LinearEquiv.symm_apply_apply, weightSpace_cocharacter_eq_iSup C.p.toSplitPinning.isSplitTorus]
  exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp)
    (Lie.targetMap_mem_weightSpace_zero _ ξ))

private theorem atChartLie_root (a : R) :
    C.atChartLie.symm (C.root a) ∈ weightSpace φ (power (C.pairedDegree ν (D.datum.root a))) := by
  change C.atChartLie.symm (C.atChartLie (C.raw a)) ∈ _
  rw [LinearEquiv.symm_apply_apply, weightSpace_cocharacter_eq_iSup C.p.toSplitPinning.isSplitTorus]
  exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem rfl (C.mem a))

private theorem atChartLie_mem_deg {n : ℤ} {Y : W}
    (hY : Y ∈ weightSpace φ (power n)) : C.atChartLie Y ∈ C.deg (C.pairedDegree ν) n := by
  classical
  let X := C.atChartLie Y
  let θ := C.pairedDegree ν
  have hs : DirectSum.IsInternal (weightSpace φ) :=
    isInternal_weightSpace_of_isSplitTorus _ _ _ isSplitTorus_gm _
  let π := weightComponentProjection _ hs (power n)
  have mem {m : ℤ} {U : V} (h : C.atChartLie.symm U ∈ weightSpace φ (power m))
      (hd : U ∈ C.deg θ m) : C.atChartLie (π (C.atChartLie.symm U)) ∈ C.deg θ n := by
    by_cases hm : m = n
    · subst m
      unfold π
      rwa [weightComponentProjection_of_mem _ hs _ h, LinearEquiv.apply_symm_apply]
    · unfold π
      rw [weightComponentProjection_of_mem_ne _ hs _ h (fun e => hm (Gm.powerHom_injective K e)),
        map_zero]
      exact Submodule.zero_mem _
  have he : C.atChartLie (π (C.atChartLie.symm X)) = C.atChartLie Y := by
    unfold X π
    rw [LinearEquiv.symm_apply_apply, weightComponentProjection_of_mem _ hs _ hY]
  rw [← he, C.expand_parts X, map_add, map_sum, map_add, map_sum, map_add, map_sum]
  refine Submodule.add_mem _ (mem (C.atChartLie_toral ν _) ?_) (Submodule.sum_mem _ fun a _ => ?_)
  · simpa only [map_zero] using (C.hasWeight_toral (C.expand.symm X).1).mem_deg (θ := θ)
  · rw [map_smul, map_smul, map_smul]
    exact Submodule.smul_mem _ _ (mem (C.atChartLie_root ν a) (C.hasWeight_root a).mem_deg)

open GradedNilpotent

private theorem raise_weight {L : Type u} [Field L]
    {G : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    [LocallyOfFiniteType G.X.hom] (χ : (Gm (Spec (CommRingCat.of L))).toGrp ⟶ G)
    {u : rationalPoints G} (hu : u ∈ (Dynamic.unipotent χ).rationalPoints)
    {j : ℤ} {Y : Additive (lieKernel G L)} (hY : Y ∈ weightAtLeast χ j) :
    u • Y - Y ∈ weightAtLeast χ (j + 1) := by
  let f : Module.End L (Additive (lieKernel G L)) :=
    (RationalLie.conjugation G u).toLinearEquiv.toLinearMap - LinearMap.id
  have h : weightAtLeast χ j ≤ (weightAtLeast χ (j + 1)).comap f := by
    refine iSup₂_le fun m hm U hU => ?_
    have ht := (adjointUnipotentExpansionStatement L G G (𝟙 G) χ).1 u hu m U
      (by rwa [Category.comp_id])
    have hid : rationalPoints.map (𝟙 G) u = u := by simp [rationalPoints.map_apply]
    rw [Category.comp_id, hid] at ht
    have hle : weightAtLeast χ (m + 1) ≤ weightAtLeast χ (j + 1) := by
      refine iSup₂_le fun n hn Z hZ => ?_
      exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem (show j + 1 ≤ n by omega) hZ)
    exact hle ht
  exact h hY

/-- The sum of the cocharacter weight spaces of weights at least `j` corresponds
to the submodule given by the coordinate inequalities defining `above`. -/
theorem atChartLie_mem_above_iff (j : ℤ) (Y : W) :
    C.atChartLie Y ∈ C.above (C.pairedDegree ν) j ↔ Y ∈ weightAtLeast φ j := by
  constructor
  · rintro ⟨ht, hr⟩
    have aux {m : ℤ} {U : V} (hm : j ≤ m)
        (h : C.atChartLie.symm U ∈ weightSpace φ (power m)) :
        C.atChartLie.symm U ∈ weightAtLeast φ j :=
      Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm h)
    have he := congrArg C.atChartLie.symm (C.expand_parts (C.atChartLie Y))
    rw [LinearEquiv.symm_apply_apply, map_add, map_sum] at he
    rw [he]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun a _ => ?_)
    · by_cases h : 0 < j
      · rw [ht h, Prod.mk_zero_zero, map_zero, map_zero]
        exact Submodule.zero_mem _
      · exact aux (le_of_not_gt h) (C.atChartLie_toral ν _)
    · rw [map_smul]
      by_cases h : C.pairedDegree ν (D.datum.root a) < j
      · rw [hr a h, zero_smul]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (aux (le_of_not_gt h) (C.atChartLie_root ν a))
  · have h : weightAtLeast φ j ≤ (C.above (C.pairedDegree ν) j).comap C.atChartLie.toLinearMap := by
      refine iSup₂_le fun m hm U hU => ?_
      change C.atChartLie U ∈ C.above (C.pairedDegree ν) j
      exact deg_le_above (C := C) (θ := C.pairedDegree ν) hm
        (C.atChartLie_mem_deg ν (n := m) (Y := U) hU)
    intro hY
    exact h hY

/-- Elements of the dynamic unipotent subgroup act trivially on every graded
piece of the chart filtration for the paired degree. -/
theorem adjoint_sub_mem_above {u : rationalPoints Gₛ}
    (hu : u ∈ (Dynamic.unipotent φ).carrier (Over.mk (𝟙 _)))
    {j : ℤ} {X : V} (hX : X ∈ C.above (C.pairedDegree ν) j) :
    adjoint C.G K (C.atChart u) X - X ∈ C.above (C.pairedDegree ν) (j + 1) := by
  obtain ⟨Y, rfl⟩ := C.atChartLie.surjective X
  rw [← C.atChartLie_smul, ← map_sub, C.atChartLie_mem_above_iff]
  rw [C.atChartLie_mem_above_iff] at hX
  exact raise_weight φ (u := u) hu hX

end Langlands.Endoscopy.Weighted.Facet.Chart
