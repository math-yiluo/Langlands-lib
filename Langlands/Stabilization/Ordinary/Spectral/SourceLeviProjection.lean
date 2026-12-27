import Langlands.Stabilization.Ordinary.Spectral.SourceConstantTerms
import Langlands.Stabilization.Ordinary.Spectral.CentralHeightProjection
import Langlands.Stabilization.Ordinary.Spectral.SourceHeightClasses
import Langlands.Stabilization.Local.Weighted.LeviHeightProof

/-! # A common central subgroup and the height projection of a source Levi -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open CategoryTheory Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)
  {C : Subgroup (rationalPoints X.G)} (hc : C ≤ Subgroup.center (rationalPoints X.G))
  (hα : X.α = Iso.refl X.G) (p : L.L.regular)

/-- The full inverse image of an ambient subgroup in the Levi. -/
abbrev sourceLeviSubgroup (C : Subgroup (rationalPoints X.G)) : Subgroup (rationalPoints M.G) :=
  C.comap L.L.chart.i.toMonoidHom

theorem sourceLeviSubgroup_center (hc : C ≤ Subgroup.center (rationalPoints X.G)) :
    sourceLeviSubgroup L C ≤ Subgroup.center (rationalPoints M.G) := by
  intro z hz
  rw [Subgroup.mem_center_iff]
  intro g
  apply L.L.chart.inj
  rw [map_mul, map_mul]
  exact Subgroup.mem_center_iff.mp (hc (show L.L.chart.i z ∈ C from hz)) _

theorem sourceLeviSubgroup_closed (hC : IsClosed (C : Set (rationalPoints X.G))) :
    IsClosed (sourceLeviSubgroup L C : Set (rationalPoints M.G)) :=
  hC.preimage L.L.chart.i.continuous

/-- Identify the common central subgroup using the group embedding of the Levi. -/
def sourceLeviCenterEquiv (hc : C ≤ Subgroup.center (rationalPoints X.G))
    (hα : X.α = Iso.refl X.G) (p : L.L.regular) :
    sourceLeviSubgroup L C ≃ₜ* C := by
  let f : sourceLeviSubgroup L C →* C :=
    (L.L.chart.i.toMonoidHom.comp (sourceLeviSubgroup L C).subtype).codRestrict C
      (fun z => z.property)
  have hf : Function.Bijective f := by
    constructor
    · intro z w e
      exact Subtype.ext (L.L.chart.inj (congrArg Subtype.val e))
    · intro c
      obtain ⟨z, hz⟩ := lift_center_at_regular hα L p (Subgroup.inclusion hc c)
      change L.L.chart.i z.val = c.val at hz
      exact ⟨⟨z.val, show L.L.chart.i z.val ∈ C by rw [hz]; exact c.property⟩, Subtype.ext hz⟩
  let e := MulEquiv.ofBijective f hf
  refine { toMulEquiv := e
           continuous_toFun := (L.L.chart.i.continuous.comp continuous_subtype_val).subtype_mk _
           continuous_invFun := ?_ }
  have he (c : C) : L.L.chart.i (e.symm c).val = c.val := congrArg Subtype.val (e.apply_symm_apply c)
  have ht : Continuous fun c : C => ((e.symm c).val, (1 : L.L.chart.U)) := by
    apply L.L.chart.product.isEmbedding.continuous_iff.mpr
    change Continuous fun c : C =>
      (rationalTwist X.α).right (L.L.chart.j (e.symm c).val) 1
    simp only [TwistedSpace.right_one, L.L.origin, he]
    exact continuous_subtype_val.mul continuous_const
  exact (continuous_fst.comp ht).subtype_mk _

theorem sourceLeviCenterEquiv_apply (z : sourceLeviSubgroup L C) :
    (sourceLeviCenterEquiv L hc hα p z).val = L.L.chart.i z.val := rfl

theorem sourceLeviCenterEquiv_symm (c : C) :
    L.L.chart.i ((sourceLeviCenterEquiv L hc hα p).symm c).val = c.val :=
  congrArg Subtype.val ((sourceLeviCenterEquiv L hc hα p).apply_symm_apply c)

theorem sourceLevi_regular_stable (i : Regular M.α) (hi : i ∈ L.L.regular)
    (z : sourceLeviSubgroup L C) :
    let _ := sourceSmul M (sourceLeviSubgroup_center L hc)
    z • i ∈ L.L.regular := by
  let _ := sourceSmul M (sourceLeviSubgroup_center L hc)
  let c := sourceCenter X ⟨L.L.chart.i z.val, hc z.property⟩
  have he : L.L.chart.j (z • i).val =
      (CentralTranslation.regular X.α c (L.L.ambient ⟨i, hi⟩)).val := by
    change L.L.chart.j (z.val * i.val) = L.L.chart.i z.val * L.L.chart.j i.val
    rw [L.L.origin, L.L.origin, map_mul, mul_assoc]
  change Nonempty (RegularModel X.α (L.L.chart.j (z • i).val))
  rw [he]
  exact (CentralTranslation.regular X.α c (L.L.ambient ⟨i, hi⟩)).property

variable (hD : ∀ b : HeightImage X.α, IsCompact ((C : Set (rationalPoints X.G)) ∩
    (fun g => (twistedHeight X.α).linear (Additive.ofMul g)) ⁻¹' {b}))

/-- The affine projection on the full logarithmic images of the source Levi. -/
def sourceLeviProjection (hc : C ≤ Subgroup.center (rationalPoints X.G))
    (hα : X.α = Iso.refl X.G) (p : L.L.regular)
    (hD : ∀ b : HeightImage X.α, IsCompact ((C : Set (rationalPoints X.G)) ∩
      (fun g => (twistedHeight X.α).linear (Additive.ofMul g)) ⁻¹' {b})) :
    CentralHeightProjection (twistedHeight X.α) (twistedHeight M.α) C (sourceLeviSubgroup L C) where
  proj := leviHeight L.L
  central := (sourceLeviCenterEquiv L hc hα p).symm
  continuous := (sourceLeviCenterEquiv L hc hα p).symm.continuous
  onto := (sourceLeviCenterEquiv L hc hα p).symm.surjective
  compact := hD
  translate x c := by
    have h := leviHeightLinear_point L.L ((sourceLeviCenterEquiv L hc hα p).symm c).val
    rw [sourceLeviCenterEquiv_symm] at h
    simp only [HeightChart.height, show (twistedHeight M.α).origin = 0 from rfl,
      show (twistedHeight X.α).origin = 0 from rfl, zero_add] at h
    rw [leviHeight, leviHeight, map_add, h, add_right_comm]

variable (hβ : M.α = Iso.refl M.G)

/-- The same central projection with valuation coordinates on the Levi side. -/
def ordinarySourceLeviProjection (hc : C ≤ Subgroup.center (rationalPoints X.G))
    (hα : X.α = Iso.refl X.G) (hβ : M.α = Iso.refl M.G) (p : L.L.regular)
    (hD : ∀ b : HeightImage X.α, IsCompact ((C : Set (rationalPoints X.G)) ∩
      (fun g => (twistedHeight X.α).linear (Additive.ofMul g)) ⁻¹' {b})) :
    CentralHeightProjection (twistedHeight X.α) (ordinaryChart M.D.reductive) C
      (sourceLeviSubgroup L C) where
  proj := leviHeight L.L ∘ (ordinaryLogEquiv M.D.reductive hβ).symm
  central := (sourceLeviCenterEquiv L hc hα p).symm
  continuous := (sourceLeviCenterEquiv L hc hα p).symm.continuous
  onto := (sourceLeviCenterEquiv L hc hα p).symm.surjective
  compact := hD
  translate x c := by
    rw [Function.comp_apply, map_add, ← ordinaryLogEquiv_linear hβ, AddEquiv.symm_apply_apply]
    exact (sourceLeviProjection L hc hα p hD).translate _ c

theorem ordinarySourceLeviProjection_height (i : Regular M.α) :
    (ordinarySourceLeviProjection L hc hα hβ p hD).proj ((ordinarySourceChart M hβ).ht i) =
      (twistedHeight X.α).height (L.L.chart.j i.val) := by
  change leviHeight L.L ((ordinaryLogEquiv M.D.reductive hβ).symm
    ((ordinaryChart M.D.reductive).height i.val)) = _
  rw [← ordinaryLogEquiv_height M.D.reductive hβ, AddEquiv.symm_apply_apply, leviHeight_point]

include hc hα hβ p hD in
theorem sourceLevi_compact_fibre (l : valuationLattice M.G) :
    IsCompact ((sourceLeviSubgroup L C : Set (rationalPoints M.G)) ∩
      (fun g => (ordinaryChart M.D.reductive).linear (Additive.ofMul g)) ⁻¹' {l}) :=
  (ordinarySourceLeviProjection L hc hα hβ p hD).compact_target l

end Langlands.Stabilization.Ordinary.Spectral
