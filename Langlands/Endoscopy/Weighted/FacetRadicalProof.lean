import Langlands.Endoscopy.Weighted.FacetRadical
import Langlands.Endoscopy.Weighted.LeviKillingPairingProof
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.SplitExistence.LieWeights
import Langlands.LocalField.ValuativeInfinite

/-! # Positive support and radical lifts in an apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

attribute [local instance] affineBaseChange

namespace Chart

variable (C : Chart R P)

private theorem point_action (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (Y : Additive (lieKernel (extG C.G) K)) :
    adjoint C.G K (C.point h) (adjoint C.G K C.g (Lie.kernelBaseChangeLinearEquiv F K C.G K Y)) =
      adjoint C.G K C.g (Lie.kernelBaseChangeLinearEquiv F K C.G K
        (adjoint (extG C.G) K (h ≫ C.p.toSplitPinning.inclusion.hom.hom) Y)) := by
  rw [← Module.End.mul_apply, ← map_mul, point, inv_mul_cancel_right,
    map_mul, Module.End.mul_apply, Lie.kernelBaseChangeLinearEquiv_adjoint]

/-- The conjugated torus fixes the toral summand and acts on each root
coordinate by the corresponding pinned character. -/
theorem adjoint_point_expand (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (H : ToralPoint D K) (z : R → K) :
    adjoint C.G K (C.point h) (C.expand (H, z)) =
      C.expand (H, fun a => (Lie.characterValue (C.L.weight (D.datum.root a)) h : K) * z a) := by
  have split (b : R → K) : C.expand (H, b) = C.expand (H, 0) + C.expand (0, b) := by
    rw [← map_add]
    simp
  rw [split z, split (fun a => _ * z a), map_add]
  congr 1
  · obtain ⟨ξ, -, hξ⟩ := C.toral H
    rw [hξ, point_action, toralVector_fixed]
  · rw [C.roots, C.roots, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hw := mem_weightSpace.mp (C.mem a) K h
    have hid : lieKernelMapLinear (extG C.G) (Algebra.ofId (CommRingCat.of K) K) (C.raw a) =
        C.raw a := congrArg Additive.ofMul (lieKernelMap_id _ _)
    rw [hid] at hw
    rw [map_smul, point_action, hw, map_smul, map_smul, smul_smul, mul_comm]

end Chart

private abbrev power (n : ℤ) (s : Lie.AffinePoints (GmF).toGrp K) : K :=
  (Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of F)) n) s : K)

/-- A coefficient on which two distinct integer powers agree must vanish. -/
private theorem zero_of_powers {m n : ℤ} (hmn : m ≠ n) {z : K}
    (hz : ∀ s : Lie.AffinePoints (GmF).toGrp K, power m s * z = power n s * z) : z = 0 := by
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  have : Infinite K := Infinite.of_injective (algebraMap F K) (algebraMap F K).injective
  by_contra hn
  apply hmn
  apply sub_eq_zero.mp
  apply splitTorus.eq_zero_of_forall_units_zpow_eq_one (k := K)
  intro c
  let e := Gm.algebraPointsEquiv (R := CommRingCat.of F) K
  have he := mul_right_cancel₀ hn (hz (e.symm c))
  unfold power at he
  rw [SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom,
    SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom] at he
  have h : e (e.symm c) ^ m = e (e.symm c) ^ n := Units.ext he
  rw [MulEquiv.apply_symm_apply] at h
  rw [zpow_sub, h, mul_inv_cancel]

namespace Chart.Coordinates

variable {C : Chart R P} (f : C.Coordinates)
  {ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ}

/-- On a cocharacter weight vector, only coordinates of that integer weight survive. -/
theorem support_of_weight (h : C.InApartment ν w) {n : ℤ} {X : RationalLie.Space C.G}
    (hX : X ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of F)) n)) :
    (n ≠ 0 → (f.coords X).1 = 0) ∧
      ∀ a : R, w (D.datum.root a) ≠ n → (f.coords X).2 a = 0 := by
  let H := B.geometricPoint (f.coords X).1
  let z := fun a : R => ((f.coords X).2 a).val
  have compare (s : Lie.AffinePoints (GmF).toGrp K) :
      (H, fun a : R => power (w (D.datum.root a)) s * z a) = power n s • (H, z) := by
    obtain ⟨t, ht, ht'⟩ := h s
    have hs : adjoint C.G K (s ≫ ν.hom.hom) (C.expand (H, z)) =
        power n s • C.expand (H, z) := by
      dsimp only [H, z]
      rw [f.spec]
      exact mem_weightSpace.mp hX K s
    rw [ht, C.adjoint_point_expand] at hs
    simp_rw [ht'] at hs
    apply C.expand.injective
    rw [map_smul]
    exact hs
  constructor
  · intro hn
    apply LinearMap.ext
    intro χ
    apply Subtype.ext
    change H χ = 0
    apply zero_of_powers (F := F) (Ne.symm hn)
    intro s
    have h0 : power 0 s = 1 := by
      unfold power
      rw [SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom, zpow_zero, Units.val_one]
    rw [h0, one_mul]
    exact congrArg (fun v : ToralPoint D K × (R → K) => v.1 χ) (compare s)
  · intro a ha
    apply Subtype.ext
    exact zero_of_powers (F := F) ha (z := z a) fun s =>
      congrArg (fun v : ToralPoint D K × (R → K) => v.2 a) (compare s)

theorem coords_injective : Function.Injective f.coords := by
  intro X Y h
  apply Lie.lieKernelMapLinear_base_injective F K C.G
  change (GeometricLie.extend K C.G X).val = (GeometricLie.extend K C.G Y).val
  rw [← f.spec, ← f.spec, h]

variable [IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom]

/-- The positive weights have no toral or nonpositive component. -/
theorem support_of_mem_radicalLie (h : C.InApartment ν w) {X : RationalLie.Space C.G}
    (hX : X ∈ C.radicalLie ν) :
    (f.coords X).1 = 0 ∧ ∀ a : R, w (D.datum.root a) ≤ 0 → (f.coords X).2 a = 0 := by
  unfold radicalLie at hX
  rw [LeviKillingPairing.range_unipotentHom] at hX
  refine Submodule.iSup_induction _ (motive := fun Y => (f.coords Y).1 = 0 ∧
    ∀ a : R, w (D.datum.root a) ≤ 0 → (f.coords Y).2 a = 0) hX ?_ ?_ ?_
  · intro n Y hY
    obtain ⟨h₁, h₂⟩ := f.support_of_weight h hY
    exact ⟨h₁ (by omega), fun a ha => h₂ a (by omega)⟩
  · simp
  · rintro Y Z ⟨hY, hY'⟩ ⟨hZ, hZ'⟩
    rw [map_add]
    exact ⟨show (f.coords Y).1 + (f.coords Z).1 = 0 by rw [hY, hZ, add_zero], fun a ha =>
      show (f.coords Y).2 a + (f.coords Z).2 a = 0 by rw [hY' a ha, hZ' a ha, add_zero]⟩

/-- Keeping positive root coordinates can be done in the rational Lie algebra. -/
theorem exists_radical_projection (h : C.InApartment ν w) (X : RationalLie.Space C.G) :
    ∃ N : C.radicalLie ν, ∀ a : R, 0 < w (D.datum.root a) → (f.coords N.val).2 a =
      (f.coords X).2 a := by
  have hX : X ∈ ⨆ n : ℤ, weightSpace ν (Gm.powerHom (Spec (CommRingCat.of F)) n) := by
    rw [Lie.iSup_weightSpace_powerHom_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun Y => ∃ N : C.radicalLie ν,
    ∀ a : R, 0 < w (D.datum.root a) → (f.coords N.val).2 a = (f.coords Y).2 a) hX ?_ ?_ ?_
  · intro n Y hY
    by_cases hn : 0 < n
    · have hm : Y ∈ C.radicalLie ν := by
        unfold radicalLie
        rw [LeviKillingPairing.range_unipotentHom]
        refine Submodule.mem_iSup_of_mem (n - 1).toNat ?_
        rw [show ((n - 1).toNat : ℤ) + 1 = n by omega]
        exact hY
      exact ⟨⟨Y, hm⟩, fun _ _ => rfl⟩
    · refine ⟨0, fun a ha => ?_⟩
      rw [(f.support_of_weight h hY).2 a (by omega)]
      simp
  · exact ⟨0, fun _ _ => rfl⟩
  · rintro Y Z ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N + M, fun a ha => ?_⟩
    change (f.coords (N.val + M.val)).2 a = _
    simp only [map_add, Prod.snd_add, Pi.add_apply, hN a ha, hM a ha]

/-- A vector supported on positive roots agrees with its rational projection. -/
theorem mem_radicalLie_iff (h : C.InApartment ν w) (X : RationalLie.Space C.G) :
    X ∈ C.radicalLie ν ↔ (f.coords X).1 = 0 ∧
      ∀ a : R, w (D.datum.root a) ≤ 0 → (f.coords X).2 a = 0 := by
  refine ⟨f.support_of_mem_radicalLie h, ?_⟩
  rintro ⟨hT, hR⟩
  obtain ⟨N, hN⟩ := f.exists_radical_projection h X
  obtain ⟨hT', hR'⟩ := f.support_of_mem_radicalLie h N.property
  have he : N.val = X := by
    apply f.coords_injective
    refine Prod.ext (hT'.trans hT.symm) (funext fun a => ?_)
    rcases lt_or_ge 0 (w (D.datum.root a)) with ha | ha
    · exact hN a ha
    · exact (hR' a ha).trans (hR a ha).symm
  exact he ▸ N.property

variable (t : Transport R k) (v : ToralPoint D ℚ) (d : ℚ)

/-- Vanishing of nonpositive and toral coordinates passes to the grade. -/
theorem reduce_mem_radical (h : C.InApartment ν w) (hr : (f.leading v d).range ≤ t.grade v d)
    (X : f.lattice v d) (hX : X.val ∈ C.radicalLie ν) :
    f.reduce v d t hr X ∈ t.radical w v d := by
  obtain ⟨hT, hR⟩ := f.support_of_mem_radicalLie h hX
  constructor
  · apply LinearMap.ext
    intro χ
    have hz : f.toralPiece v d X χ = 0 := by
      apply Subtype.ext
      change (f.coords X.val).1 χ = 0
      rw [hT, LinearMap.zero_apply]
    exact (congrArg (P.graded.reduce d) hz).trans (map_zero _)
  · intro a ha
    have hz : (⟨(f.coords X.val).2 a, X.property.2 a⟩ : P.graded.piece (rootDepth v d a)) = 0 :=
      Subtype.ext (hR a ha)
    exact (congrArg (P.graded.reduce _) hz).trans (map_zero _)

/-- Projecting an ambient lift preserves the depth bounds and the positive residues. -/
theorem image_reduce_radical (h : C.InApartment ν w) (hr : (f.leading v d).range = t.grade v d) :
    f.reduce v d t hr.le '' {X : f.lattice v d | X.val ∈ C.radicalLie ν} =
      (t.radical w v d : Set (t.grade v d)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨X, hX, rfl⟩
    exact f.reduce_mem_radical t v d h hr.le X hX
  · intro y hy
    obtain ⟨X, hX⟩ := f.reduce_surjective v d t hr y
    obtain ⟨N, hN⟩ := f.exists_radical_projection h X.val
    obtain ⟨hT, hR⟩ := f.support_of_mem_radicalLie h N.property
    have hl : N.val ∈ f.lattice v d := by
      constructor
      · intro χ
        rw [hT, LinearMap.zero_apply]
        exact (P.graded.piece d).zero_mem
      · intro a
        rcases lt_or_ge 0 (w (D.datum.root a)) with ha | ha
        · rw [hN a ha]
          exact X.property.2 a
        · rw [hR a ha]
          exact (P.graded.piece _).zero_mem
    let Z : f.lattice v d := ⟨N.val, hl⟩
    have hz := f.reduce_mem_radical t v d h hr.le Z N.property
    refine ⟨Z, N.property, Subtype.ext (Prod.ext (hz.1.trans hy.1.symm) (funext fun a => ?_))⟩
    rcases lt_or_ge 0 (w (D.datum.root a)) with ha | ha
    · rw [← hX]
      exact congrArg (P.graded.reduce (rootDepth v d a)) (Subtype.ext (hN a ha))
    · exact (hz.2 a ha).trans (hy.2 a ha).symm

end Chart.Coordinates

/-- The rational radical and its reduction in the chart of the cocharacter. -/
theorem radicalSupport : RadicalSupportStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C f ν _ w h
  exact ⟨f.mem_radicalLie_iff h, f.exists_radical_projection h,
    fun t v d => f.image_reduce_radical t v d h⟩

end Langlands.Endoscopy.Weighted.Facet
