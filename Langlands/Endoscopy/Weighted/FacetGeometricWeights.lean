import Langlands.Endoscopy.Weighted.FacetParabolicModel
import Langlands.Endoscopy.Weighted.FacetRadicalProof
import Langlands.GroupScheme.Lie.KernelBaseChangeSpan
import Langlands.GroupScheme.FlagCoreLinear
import Langlands.GroupScheme.Dynamic.RepresentedStructure

/-! # Geometric Lie supports of apartment cocharacters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "base" => Spec (CommRingCat.of F)
local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))

variable {C : Chart R P}
  {ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ}

private abbrev powerValue (n : ℤ) (s : Lie.AffinePoints (GmF).toGrp K) : K :=
  (Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of F)) n) s : K)

private theorem power_mul_cancel {m n : ℤ} (hmn : m ≠ n) {z : K}
    (hz : ∀ s : Lie.AffinePoints (GmF).toGrp K, powerValue m s * z = powerValue n s * z) :
    z = 0 := by
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  have : Infinite K := Infinite.of_injective (algebraMap F K) (algebraMap F K).injective
  by_contra hn
  apply hmn
  apply FlagCore.eq_of_forall_zpow_eq (k := K)
  intro c
  let e := Gm.algebraPointsEquiv (R := CommRingCat.of F) K
  have he := mul_right_cancel₀ hn (hz (e.symm c))
  unfold powerValue at he
  rw [SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom,
    SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom] at he
  have h : e (e.symm c) ^ m = e (e.symm c) ^ n := Units.ext he
  rwa [MulEquiv.apply_symm_apply] at h

local notation "extLie" => lieKernelMapLinear C.G (Algebra.ofId F K)

/-- A rational weight vector after extension to the separable closure has
only coordinates of its weight. This uses the chart alone. -/
theorem InApartment.weight_support (h : C.InApartment ν w) {n : ℤ}
    {X : RationalLie.Space C.G} (hX : X ∈ weightSpace ν (Gm.powerHom base n)) :
    let Y := C.expand.symm (extLie X)
    (n ≠ 0 → Y.1 = 0) ∧ ∀ a : R, w (D.datum.root a) ≠ n → Y.2 a = 0 := by
  let Y := C.expand.symm (extLie X)
  have hy : C.expand (Y.1, Y.2) = extLie X := C.expand.apply_symm_apply _
  have compare (s : Lie.AffinePoints (GmF).toGrp K) :
      (Y.1, fun a : R => powerValue (w (D.datum.root a)) s * Y.2 a) =
        powerValue n s • Y := by
    obtain ⟨t, ht, ht'⟩ := h s
    have hs := mem_weightSpace.mp hX K s
    rw [← hy, ht, C.adjoint_point_expand] at hs
    simp_rw [ht'] at hs
    apply C.expand.injective
    rw [map_smul]
    exact hs
  constructor
  · intro hn
    apply LinearMap.ext
    intro χ
    apply power_mul_cancel (F := F) (Ne.symm hn)
    intro s
    have h0 : powerValue 0 s = 1 := by
      unfold powerValue
      rw [SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom, zpow_zero, Units.val_one]
    rw [h0, one_mul]
    exact congrArg (fun v : ToralPoint D K × (R → K) => v.1 χ) (compare s)
  · intro a ha
    exact power_mul_cancel (F := F) ha (z := Y.2 a) fun s =>
      congrArg (fun v : ToralPoint D K × (R → K) => v.2 a) (compare s)

/-- Retain the toral part and the roots with weights in `s`. -/
def weightProjection (C : Chart R P) (w : D.X →ₗ[ℤ] ℤ) (s : Set ℤ) :
    Module.End K (Additive (lieKernel C.G K)) := by
  classical
  let f : Module.End K (ToralPoint D K × (R → K)) := {
    toFun := fun Y => (Y.1, fun a => if w (D.datum.root a) ∈ s then Y.2 a else 0)
    map_add' := by
      intro X Y
      refine Prod.ext rfl (funext fun a => ?_)
      by_cases ha : w (D.datum.root a) ∈ s <;> simp [ha]
    map_smul' := by
      intro c X
      refine Prod.ext rfl (funext fun a => ?_)
      by_cases ha : w (D.datum.root a) ∈ s <;> simp [ha] }
  exact C.expand.toLinearMap ∘ₗ f ∘ₗ C.expand.symm.toLinearMap

theorem weightProjection_expand (C : Chart R P) (w : D.X →ₗ[ℤ] ℤ) (s : Set ℤ)
    (H : ToralPoint D K) (z : R → K) [DecidablePred (· ∈ s)] :
    C.weightProjection w s (C.expand (H, z)) =
      C.expand (H, fun a : R => if w (D.datum.root a) ∈ s then z a else 0) := by
  classical
  simp only [weightProjection, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.coe_mk, AddHom.coe_mk]

theorem InApartment.project_weight (h : C.InApartment ν w) {s : Set ℤ} (hs : 0 ∈ s)
    {n : ℤ} {X : RationalLie.Space C.G} (hX : X ∈ weightSpace ν (Gm.powerHom base n))
    [Decidable (n ∈ s)] :
    C.weightProjection w s (extLie X) = if n ∈ s then extLie X else 0 := by
  classical
  obtain ⟨ht, hz⟩ := h.weight_support hX
  let Y := C.expand.symm (extLie X)
  have hy : extLie X = C.expand (Y.1, Y.2) := (C.expand.apply_symm_apply _).symm
  rw [hy, weightProjection_expand]
  by_cases hn : n ∈ s
  · rw [ite_eq_left hn]
    refine congrArg C.expand (Prod.ext rfl (funext fun a => ?_))
    by_cases ha : w (D.datum.root a) ∈ s
    · exact ite_eq_left ha
    · exact (ite_eq_right ha).trans (hz a (fun e => ha (e.symm ▸ hn))).symm
  · rw [ite_eq_right hn, ← map_zero C.expand]
    refine congrArg C.expand (Prod.ext (ht (fun he => hn (he.symm ▸ hs))) (funext fun a => ?_))
    by_cases ha : w (D.datum.root a) ∈ s
    · exact (ite_eq_left ha).trans (hz a (fun e => hn (e ▸ ha)))
    · exact ite_eq_right ha

/-- If the rational differential image is a sum of weights including zero,
the geometric differential image consists of the vectors fixed by the
corresponding projection. -/
theorem InApartment.mem_range_iff_fixed (h : C.InApartment ν w)
    {H : GroupScheme base} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (j : H ⟶ C.G) (b : ℕ → ℤ) (hb : 0 ∈ Set.range b)
    (hj : LinearMap.range (Lie.targetMapLinear j F) =
      ⨆ n : ℕ, weightSpace ν (Gm.powerHom base (b n)))
    (X : Additive (lieKernel C.G K)) :
    X ∈ LinearMap.range (Lie.targetMapLinear j K) ↔
      C.weightProjection w (Set.range b) X = X := by
  classical
  let p := C.weightProjection w (Set.range b)
  constructor
  · intro hX
    have hspan := Lie.range_targetMapLinear_le_span K j _ hj.le hX
    clear hX
    change p X = X
    induction hspan using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨Y, hY, rfl⟩ := hY
      refine Submodule.iSup_induction _ (motive := fun Z => p (extLie Z) = extLie Z)
        hY ?_ ?_ ?_
      · intro n Z hZ
        exact (h.project_weight hb hZ).trans (ite_eq_left (Set.mem_range_self n))
      · rw [map_zero, map_zero]
      · intro a c ha hc
        rw [map_add, map_add, ha, hc]
    | zero => exact map_zero _
    | add a c _ _ ha hc => rw [map_add, ha, hc]
    | smul c a _ ha => rw [map_smul, ha]
  · intro hX
    rw [← hX]
    clear hX
    have hspan := Lie.mem_span_range_lieKernelMapLinear C.G K X
    induction hspan using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨Y, rfl⟩ := hY
      have ht : Y ∈ ⨆ n : ℤ, weightSpace ν (Gm.powerHom base n) := by
        rw [Lie.iSup_weightSpace_powerHom_eq_top]
        exact Submodule.mem_top
      refine Submodule.iSup_induction _ (motive := fun Z => p (extLie Z) ∈
        LinearMap.range (Lie.targetMapLinear j K)) ht ?_ ?_ ?_
      · intro n Z hZ
        change C.weightProjection w _ _ ∈ _
        rw [h.project_weight hb hZ]
        split
        · next hn =>
          obtain ⟨m, rfl⟩ := hn
          apply Lie.lieKernelMapLinear_mem_range_targetMapLinear
          rw [hj]
          exact Submodule.mem_iSup_of_mem m hZ
        · exact Submodule.zero_mem _
      · rw [map_zero, map_zero]
        exact Submodule.zero_mem _
      · intro a c ha hc
        rw [map_add, map_add]
        exact Submodule.add_mem _ ha hc
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a c _ _ ha hc => rw [map_add]; exact Submodule.add_mem _ ha hc
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

/-- In chart coordinates the projection condition becomes a support test. -/
theorem InApartment.mem_range_iff (h : C.InApartment ν w)
    {H : GroupScheme base} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (j : H ⟶ C.G) (b : ℕ → ℤ) (hb : 0 ∈ Set.range b)
    (hj : LinearMap.range (Lie.targetMapLinear j F) =
      ⨆ n : ℕ, weightSpace ν (Gm.powerHom base (b n)))
    (X : ToralPoint D K) (z : R → K) :
    C.expand (X, z) ∈ LinearMap.range (Lie.targetMapLinear j K) ↔
      ∀ a : R, w (D.datum.root a) ∉ Set.range b → z a = 0 := by
  classical
  rw [h.mem_range_iff_fixed j b hb hj, weightProjection_expand, C.expand.injective.eq_iff]
  constructor
  · intro he a ha
    exact ((ite_eq_right ha).symm.trans
      (congrArg (fun Y : ToralPoint D K × (R → K) => Y.2 a) he)).symm
  · intro he
    refine Prod.ext rfl (funext fun a => ?_)
    by_cases ha : w (D.datum.root a) ∈ Set.range b
    · exact ite_eq_left ha
    · exact (ite_eq_right ha).trans (he a ha).symm

open Dynamic.Affine in
/-- The geometric Lie algebra of the dynamic centralizer has exactly
the roots of weight zero. -/
theorem InApartment.mem_centralizer_iff (h : C.InApartment ν w)
    (X : ToralPoint D K) (z : R → K) :
    (C.expand (X, z)).toMul.val ∈ (Dynamic.centralizer ν).carrier _ ↔
      ∀ a : R, w (D.datum.root a) ≠ 0 → z a = 0 := by
  have hc := isClosedSubgroup_centralizerHom ν
  have : IsAffineHom (centralizerScheme ν).X.hom := hc.isAffineHom
  have : LocallyOfFiniteType (centralizerScheme ν).X.hom := hc.locallyOfFiniteType
  have hr := isRepresentedBy_centralizerHom ν
  have hj : LinearMap.range (Lie.targetMapLinear (centralizerHom ν) F) =
      ⨆ _ : ℕ, weightSpace ν (Gm.powerHom base 0) := by
    rw [iSup_const]
    ext Y
    rw [mem_range_of_represented_iff hr]
    exact (dynamicLie F C.G ν Y.toMul).1
  rw [← mem_range_of_represented_iff hr,
    h.mem_range_iff _ (fun _ => 0) ⟨0, rfl⟩ hj]
  simp [eq_comm]

open Dynamic.Affine in
/-- The geometric Lie algebra of the dynamic parabolic has exactly
the roots of nonnegative weight. -/
theorem InApartment.mem_parabolic_iff (h : C.InApartment ν w)
    (X : ToralPoint D K) (z : R → K) :
    (C.expand (X, z)).toMul.val ∈ (Dynamic.parabolic ν).carrier _ ↔
      ∀ a : R, w (D.datum.root a) < 0 → z a = 0 := by
  have hc := isClosedSubgroup_parabolicHom ν
  have : IsAffineHom (parabolicScheme ν).X.hom := hc.isAffineHom
  have : LocallyOfFiniteType (parabolicScheme ν).X.hom := hc.locallyOfFiniteType
  have hr := isRepresentedBy_parabolicHom ν
  have hj : LinearMap.range (Lie.targetMapLinear (parabolicHom ν) F) =
      ⨆ n : ℕ, weightSpace ν (Gm.powerHom base n) := by
    ext Y
    rw [mem_range_of_represented_iff hr]
    exact (dynamicLie F C.G ν Y.toMul).2.1
  rw [← mem_range_of_represented_iff hr,
    h.mem_range_iff _ (fun n => n) ⟨0, rfl⟩ hj]
  have hn (m : ℤ) : m ∉ Set.range (fun n : ℕ => (n : ℤ)) ↔ m < 0 := by
    constructor
    · intro hm
      by_contra! he
      exact hm ⟨m.toNat, Int.toNat_of_nonneg he⟩
    · rintro hm ⟨n, rfl⟩
      exact (not_lt_of_ge (Int.natCast_nonneg n)) hm
  simp_rw [hn]

end Langlands.Endoscopy.Weighted.Facet.Chart
