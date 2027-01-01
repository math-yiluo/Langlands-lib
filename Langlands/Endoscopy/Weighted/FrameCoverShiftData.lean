import Langlands.Endoscopy.Weighted.FrameCoverBase
import Langlands.Endoscopy.Weighted.DiagramShiftRestriction
import Langlands.Endoscopy.Weighted.DiagramCentersProof
import Langlands.Endoscopy.Weighted.CommonPinnedPosition
import Langlands.Endoscopy.Weighted.DiagramForwardShiftRestrictionProof

/-! # Recovering the shift comparison from the cover and the center -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted
open GroupScheme LocalDuality Nonstandard CentralProjection DiagramCentersProof
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace DiagramInnerData
variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p n : DiagramPinned F K} {L : DiagramLieData m a h b g}
  (I : DiagramInnerData L p) (t : p.pin.torus ⟶ n.pin.torus)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)

/-- An integral extension of the cover comparison, with equivariance
required only on the center of the barred ambient group. -/
structure CenterExtension (I : DiagramInnerData L p) (n : DiagramPinned F K)
    (t : p.pin.torus ⟶ n.pin.torus) where
  inner : g.datum.Y ≃ₗ[ℤ] n.datum.Y
  projects : ∀ y, inner (L.C.e y) =
    RealTorusSpace.cocharacterMapInt ((𝕋).map t) (I.inner y)
  central : ∀ z ∈ centralLattice g.datum, inner z ∈ centralLattice n.datum
  star : ∀ (σ : K ≃ₐ[F] K) (z : centralLattice g.datum),
    inner ((pinningStar g.pin σ).val.coweightEquiv.symm z.val) =
      (pinningStar n.pin σ).val.coweightEquiv.symm (inner z.val)

namespace CenterExtension
variable {I t} (E : I.CenterExtension n t)

def center : centralLattice g.datum →ₗ[ℤ] centralLattice n.datum :=
  E.inner.toLinearMap.restrict E.central

/-- After multiplication by the Weyl group order every cocharacter
is the sum of an integral cover image and a central cocharacter. -/
theorem decompose (L : DiagramLieData m a h b g) (y : g.datum.Y) :
    ∃ (k : ℕ) (x : L.E.Y) (z : centralLattice g.datum),
      0 < k ∧ k • y = L.C.e x + z.val := by
  have := Langlands.Ngo.finite_weylGroup g.datum.datum.flip
  let := Fintype.ofFinite g.datum.datum.flip.weylGroup
  have h := sub_norm_mem_coroot g.datum y
  rw [← L.C.cover] at h
  obtain ⟨x, hx⟩ := h
  exact ⟨_, x, ⟨_, norm_mem_central g.datum y⟩, Nat.card_pos, (eq_sub_iff_add_eq.mp hx).symm⟩

theorem inner_unique (E' : I.CenterExtension n t) (hc : ∀ z, E.center z = E'.center z) :
    E.inner = E'.inner := by
  apply LinearEquiv.ext
  intro y
  obtain ⟨k, x, z, hk, hy⟩ := decompose L y
  have h : E.inner z.val = E'.inner z.val := congrArg Subtype.val (hc z)
  apply smul_right_injective n.datum.Y (Int.natCast_ne_zero.mpr hk.ne')
  dsimp only
  rw [natCast_zsmul, natCast_zsmul, ← map_nsmul, ← map_nsmul, hy, map_add, map_add,
    E.projects, E'.projects, h]

theorem projection : E.inner.toLinearMap.comp (L.C.e.comp I.inner.symm.toLinearMap) =
    RealTorusSpace.cocharacterMapInt ((𝕋).map t) := by
  ext y
  exact (E.projects (I.inner.symm y)).trans
    (congrArg (RealTorusSpace.cocharacterMapInt ((𝕋).map t)) (I.inner.apply_symm_apply y))

theorem torus {f : p.group ⟶ n.group}
    (ht : p.pin.inclusion ≫ f = CommGroupScheme.groupHom t ≫ n.pin.inclusion) :
    IsLeviTorusMap (p := p) (n := n) f
      (E.inner.toLinearMap.comp (L.C.e.comp I.inner.symm.toLinearMap)) := by
  rw [E.projection]
  have h := congrArg (𝔹).map ht
  rw [Functor.map_comp, Functor.map_comp] at h
  intro y
  have h' : p.pin.toSplitPinning.inclusion ≫ (𝔹).map f =
      CommGroupScheme.groupHom ((𝕋).map t) ≫ n.pin.toSplitPinning.inclusion := h
  rw [h']
  exact (Category.assoc (CommGroupScheme.groupHom y)
    (CommGroupScheme.groupHom ((𝕋).map t)) n.pin.toSplitPinning.inclusion).symm

variable (R : LeviCoverRoots p n t)

theorem roots (i : p.datum.I) (y : g.datum.Y) :
    n.datum.datum.root' (R.index i) (E.inner y) = g.datum.datum.root' (I.ambient i) y := by
  obtain ⟨k, x, z, hk, hy⟩ := decompose L y
  have hl := mem_centralLattice.mp (E.central z.val z.property) (R.index i)
  have hr := mem_centralLattice.mp z.property (I.ambient i)
  apply smul_right_injective ℤ (Int.natCast_ne_zero.mpr hk.ne')
  dsimp only
  rw [natCast_zsmul, natCast_zsmul, ← map_nsmul, ← map_nsmul, ← map_nsmul, hy, map_add,
    map_add, map_add, hl, hr, E.projects, R.eval, I.ambientRoot]

variable {f : p.group ⟶ n.group} (hcov : IsAmbientLeviCover (p := p) (n := n) f)
  (ht : p.pin.inclusion ≫ f = CommGroupScheme.groupHom t ≫ n.pin.inclusion)

def shift : DiagramShiftData I n where
  f := f
  cover := hcov
  inner := E.inner
  torus := E.torus ht
  index := R.index
  roots := E.roots R
  center := E.center
  central := fun _ => rfl
  star := fun σ y => Subtype.ext (E.star σ y)

theorem based (hs : ∀ i, i ∈ p.datum.simple ↔ R.index i ∈ n.datum.simple) :
    (E.shift R hcov ht).Based := by
  refine ⟨hs, fun i => ?_⟩
  change E.inner.toLinearMap.comp (L.C.e.comp I.inner.symm.toLinearMap)
    (p.datum.datum.coroot i) = n.datum.datum.coroot (R.index i)
  rw [E.projection]
  exact R.coroot i

theorem restrict_cover (D : DiagramShiftData I n)
    (ht : p.pin.inclusion ≫ D.f = CommGroupScheme.groupHom t ≫ n.pin.inclusion) :
    D.coverMap = RealTorusSpace.cocharacterMapInt ((𝕋).map t) := by
  apply LinearMap.ext
  intro y
  apply DiagramForwardShiftRestrictionProof.detect
  have h := congrArg (𝔹).map ht
  rw [Functor.map_comp, Functor.map_comp] at h
  have h' : p.pin.toSplitPinning.inclusion ≫ (𝔹).map D.f =
      CommGroupScheme.groupHom ((𝕋).map t) ≫ n.pin.toSplitPinning.inclusion := h
  rw [DiagramForwardShiftRestrictionProof.cover_torus, Category.assoc, h']
  exact (Category.assoc (CommGroupScheme.groupHom y)
    (CommGroupScheme.groupHom ((𝕋).map t)) n.pin.toSplitPinning.inclusion).symm

def of_shift (D : DiagramShiftData I n)
    (ht : p.pin.inclusion ≫ D.f = CommGroupScheme.groupHom t ≫ n.pin.inclusion) :
    I.CenterExtension n t where
  inner := D.inner
  projects y := by
    rw [← restrict_cover D ht]
    change D.inner (L.C.e y) = D.inner (L.C.e (I.inner.symm (I.inner y)))
    rw [I.inner.symm_apply_apply]
  central z hz := by
    rw [← show (D.center ⟨z, hz⟩).val = D.inner z from D.central ⟨z, hz⟩]
    exact (D.center ⟨z, hz⟩).property
  star σ z := by
    have h := congrArg Subtype.val (D.star σ z)
    rw [D.central] at h
    rw [← D.central z]
    exact h

end CenterExtension

theorem shift_iff : Nonempty (DiagramShiftData I n) ↔
    ∃ f : p.group ⟶ n.group, IsAmbientLeviCover (p := p) (n := n) f ∧
      ∃ t : p.pin.torus ⟶ n.pin.torus,
        p.pin.inclusion ≫ f = CommGroupScheme.groupHom t ≫ n.pin.inclusion ∧
        Nonempty (I.CenterExtension n t) := by
  constructor
  · rintro ⟨D⟩
    obtain ⟨v, hv⟩ := D.torus.factors
    exact ⟨D.f, D.cover, Additive.ofMul v, hv.symm,
      ⟨CenterExtension.of_shift (t := Additive.ofMul v) D hv.symm⟩⟩
  · rintro ⟨f, hf, t, ht, ⟨E⟩⟩
    obtain ⟨R⟩ := LeviCoverRoots.of_cover hf t ht
    exact ⟨E.shift R hf ht⟩

end DiagramInnerData
end Langlands.Endoscopy.Weighted
