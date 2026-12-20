import Langlands.Endoscopy.Weighted.CentralSupport
import Langlands.Endoscopy.Weighted.InducedRegularProof

/-! # Compact support of the auxiliary average in families: proof -/

noncomputable section
open Filter Topology Pointwise
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v s r

/-! ## The hyperspecial coset -/

namespace Ordinary

variable {A : Tests.{u,v}} (D : Ordinary A)

/-- Left translation by an element of the chosen compact open subgroup preserves
the hyperspecial coset. -/
theorem left_mem_coset {k : D.G} (hk : k ∈ D.measure.K) {p : D.X} (hp : p ∈ D.coset) :
    D.space.left k p ∈ D.coset := by
  obtain ⟨g, hg, rfl⟩ := hp
  refine ⟨k * g, D.measure.K.mul_mem hk hg, ?_⟩
  change D.space.left (k * g) D.point = D.space.left k (D.space.left g D.point)
  rw [D.space.mul_left]

/-- Left translation by an element of the chosen compact open subgroup does not
change membership in the hyperspecial coset. -/
theorem left_mem_coset_iff {k : D.G} (hk : k ∈ D.measure.K) (p : D.X) :
    D.space.left k p ∈ D.coset ↔ p ∈ D.coset := by
  refine ⟨fun h => ?_, D.left_mem_coset hk⟩
  have h' := D.left_mem_coset (D.measure.K.inv_mem hk) h
  rwa [← D.space.mul_left, inv_mul_cancel, D.space.one_left] at h'

variable [TopologicalSpace D.X]

/-- For a topological twisted space, the hyperspecial coset is compact and clopen. -/
theorem coset_compact_clopen (h : D.space.IsTopological) :
    IsCompact D.coset ∧ IsClopen D.coset := by
  let e := D.space.chartHomeomorph h D.point
  have he : D.coset = e '' (D.measure.K : Set D.G) := rfl
  have hK : IsClopen (D.measure.K : Set D.G) :=
    ⟨D.measure.K.isClosed_of_isOpen D.measure.isOpen, D.measure.isOpen⟩
  rw [he]
  exact ⟨e.isCompact_image.mpr D.measure.isCompact,
    ⟨e.isClosed_image.mpr hK.1, e.isOpen_image.mpr hK.2⟩⟩

/-- Left translation on a topological twisted space, as a homeomorphism. -/
def leftHomeomorph (h : D.space.IsTopological) (g : D.G) : D.X ≃ₜ D.X where
  toFun := D.space.left g
  invFun := D.space.left g⁻¹
  left_inv p := by rw [← D.space.mul_left, inv_mul_cancel, D.space.one_left]
  right_inv p := by rw [← D.space.mul_left, mul_inv_cancel, D.space.one_left]
  continuous_toFun := h.continuous_left.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := h.continuous_left.comp (continuous_const.prodMk continuous_id)

/-- Preimages of compact clopen sets under left translation are compact and clopen. -/
theorem left_preimage_compact_clopen (h : D.space.IsTopological) (g : D.G) {U : Set D.X}
    (hU : IsCompact U) (hU' : IsClopen U) :
    IsCompact (D.space.left g ⁻¹' U) ∧ IsClopen (D.space.left g ⁻¹' U) :=
  ⟨(D.leftHomeomorph h g).isCompact_preimage.mpr hU,
    hU'.preimage (D.leftHomeomorph h g).continuous⟩

end Ordinary

/-! ## Height bound and cell constancy -/

variable {B : Tests.{u,v}} {C : Type s} [TopologicalSpace C]

namespace AuxiliaryHeight

variable {D : Auxiliary B} {q : B.Index → C} (H : AuxiliaryHeight D q)

/-- The unit term of a central translate is the weighted integral of the lift
against the indicator of the pulled-back hyperspecial coset. -/
theorem r_atCenter {c : C} {τ} (hτ : τ ∈ geometricAt B (classFilter q c)) (z : D.C) :
    D.ordinary.r (D.atCenter z τ) =
      D.ordinary.J D.ordinary.measure.μ
        (((D.ordinary.space.left (H.center z)) ⁻¹' D.ordinary.coset).indicator fun _ => 1)
        (D.lift τ) := by
  let _ := H.topX
  obtain ⟨hc, hc'⟩ := D.ordinary.coset_compact_clopen H.action
  exact H.translate c τ hτ _ hc hc' z

/-- A nonzero unit term of the translate by `z` forces `v(z) y(c)` into the height
of the hyperspecial coset. -/
theorem height_mem {c : C} {τ} (hτ : τ ∈ geometricAt B (classFilter q c)) (z : D.C)
    (hne : D.ordinary.r (D.atCenter z τ) ≠ 0) : H.v z * H.y c ∈ H.h '' D.ordinary.coset := by
  let _ := H.topX
  by_contra hnot
  apply hne
  rw [H.r_atCenter hτ z]
  obtain ⟨hc, hc'⟩ := D.ordinary.coset_compact_clopen H.action
  obtain ⟨hU, hU'⟩ := D.ordinary.left_preimage_compact_clopen H.action (H.center z) hc hc'
  refine H.support c τ hτ _ hU hU' fun x hx hxc => hnot ?_
  refine ⟨D.ordinary.space.left (H.center z) x, hx, ?_⟩
  rw [H.equivariant, hxc]

include H in
/-- The unit term of the translate is constant on the integral central coset of `z`. -/
theorem r_atCenter_cell {c : C} {τ} (hτ : τ ∈ geometricAt B (classFilter q c)) {z w : D.C}
    (hw : w ∈ D.cell z) : D.ordinary.r (D.atCenter w τ) = D.ordinary.r (D.atCenter z τ) := by
  rw [H.r_atCenter hτ w, H.r_atCenter hτ z]
  have hk : H.center (z⁻¹ * w) ∈ D.ordinary.measure.K := H.integral (z⁻¹ * w) hw
  have hw' : H.center w = H.center (z⁻¹ * w) * H.center z := by
    rw [Subgroup.mem_center_iff.mp (H.central z) (H.center (z⁻¹ * w)), ← map_mul,
      mul_inv_cancel_left]
  have hpre : (D.ordinary.space.left (H.center w)) ⁻¹' D.ordinary.coset =
      (D.ordinary.space.left (H.center z)) ⁻¹' D.ordinary.coset := by
    ext x
    simp only [Set.mem_preimage]
    rw [hw', D.ordinary.space.mul_left, D.ordinary.left_mem_coset_iff hk]
  rw [hpre]

end AuxiliaryHeight

/-- The height bound for nonzero unit terms and constancy on integral central
cosets. -/
theorem heightControl : HeightControlStatement.{u,v,s} := by
  intro B C _ D q H c τ hτ z
  exact ⟨H.height_mem hτ z, fun w hw => H.r_atCenter_cell hτ hw⟩

/-! ## One finite family of cosets near a compact set of classes -/

namespace Auxiliary

variable (D : Auxiliary B)

/-- For a fixed finite family of cosets, the distributions it resolves form a
submodule. -/
def resolvesSubmodule (P : Finset D.C) : Submodule ℂ (Dist B) where
  carrier := {δ | D.Resolves P δ}
  zero_mem' := by
    show D.Resolves P 0
    refine ⟨fun x _ z _ => ?_, fun z _ => ?_⟩ <;> simp only [map_zero]
  add_mem' := by
    rintro δ ε ⟨hδ₁, hδ₂⟩ ⟨hε₁, hε₂⟩
    show D.Resolves P (δ + ε)
    refine ⟨fun x hx z hz => ?_, fun z hz => ?_⟩
    · simp only [map_add, hδ₁ x hx z hz, hε₁ x hx z hz]
    · simp only [map_add, hδ₂ z hz, hε₂ z hz, add_zero]
  smul_mem' := by
    rintro a δ ⟨hδ₁, hδ₂⟩
    show D.Resolves P (a • δ)
    refine ⟨fun x hx z hz => ?_, fun z hz => ?_⟩
    · simp only [map_smul, hδ₁ x hx z hz]
    · simp only [map_smul, hδ₂ z hz, smul_zero]

theorem mem_resolvesSubmodule {P : Finset D.C} {δ : Dist B} :
    δ ∈ D.resolvesSubmodule P ↔ D.Resolves P δ := Iff.rfl

end Auxiliary

namespace AuxiliaryHeight

variable {D : Auxiliary B} {q : B.Index → C} (H : AuxiliaryHeight D q)

include H in
/-- Cosets covering the central elements whose height bound meets a compact set
of class heights resolve all local duals over that set. -/
theorem resolves_of_cover {W : Set C} (hW : IsCompact W) :
    ∃ P : Finset D.C, D.DisjointCells P ∧
      ∀ c ∈ W, ∀ τ ∈ geometricAt B (classFilter q c), D.Resolves P τ := by
  let _ := H.topX
  obtain ⟨hc, -⟩ := D.ordinary.coset_compact_clopen H.action
  have hS : IsCompact (H.v ⁻¹' (H.h '' D.ordinary.coset * (H.y '' W)⁻¹)) :=
    H.proper _ ((hc.image H.continuous).mul (hW.image H.classes).inv)
  obtain ⟨P, hdisj, hcover⟩ := D.exists_disjointCells_cover hS
  refine ⟨P, hdisj, fun c hcW τ hτ => ⟨fun x _ z hz => H.r_atCenter_cell hτ hz, fun z hz => ?_⟩⟩
  by_contra hne
  obtain ⟨x, hx, hzx⟩ := hcover z (by
    rw [Set.mem_preimage, ← mul_inv_cancel_right (H.v z) (H.y c)]
    exact Set.mul_mem_mul (H.height_mem hτ z hne)
      (Set.inv_mem_inv.mpr (Set.mem_image_of_mem _ hcW)))
  exact hz x hx hzx

end AuxiliaryHeight

/-- One finite family of disjoint central cosets resolves every distribution in
the sum of the local duals over a neighborhood of a compact set of classes. -/
theorem uniformCells : UniformCellsStatement.{u,v,s} := by
  intro B C _ _ D q H K hK
  obtain ⟨W, hW, hKW⟩ := exists_compact_superset hK
  obtain ⟨P, hdisj, hres⟩ := H.resolves_of_cover hW
  refine ⟨P, interior W, hdisj, isOpen_interior, hKW, fun τ hτ => ?_⟩
  rw [← D.mem_resolvesSubmodule]
  refine (iSup₂_le fun c hc => ?_ : (⨆ c ∈ interior W, geometricAt B (classFilter q c)) ≤
    D.resolvesSubmodule P) hτ
  exact fun τ hτ => hres c (interior_subset hc) τ hτ

/-! ## Translates of a geometric distribution -/

/-- A geometric distribution and its translates along a filter on which the
class maps tend pointwise to the identity are resolved by one family of cosets. -/
theorem shiftedCells : ShiftedCellsStatement.{u,v,s,r} := by
  intro B C _ _ D q H X L b σ hσ hq hL δ hδ
  have hδ' : δ ∈ ⨆ c, geometricAt B (classFilter q c) := hδ
  obtain ⟨F, hF⟩ := Submodule.mem_iSup_iff_exists_finset.mp hδ'
  obtain ⟨P, U, hdisj, hU, hFU, hres⟩ :=
    uniformCells.{u,v,s} B C D q H (F : Set C) F.finite_toSet.isCompact
  have hmono : (⨆ c ∈ F, geometricAt B (classFilter q c)) ≤
      ⨆ c ∈ U, geometricAt B (classFilter q c) :=
    iSup₂_le fun c hc => le_iSup₂ (f := fun c (_ : c ∈ U) => geometricAt B (classFilter q c))
      c (hFU hc)
  refine ⟨P, hdisj, hres δ (hmono hF), ?_⟩
  have hev : ∀ᶠ a in L, ∀ c ∈ F, σ a c ∈ U :=
    (Filter.eventually_all_finset F).mpr fun c hc => (hL c).eventually (hU.eventually_mem (hFU hc))
  filter_upwards [hev] with a ha
  apply hres
  have hmap : (⨆ c ∈ F, geometricAt B (classFilter q c)) ≤
      (⨆ c ∈ U, geometricAt B (classFilter q c)).comap (b a).onDist := by
    refine iSup₂_le fun c hc τ hτ => ?_
    exact le_iSup₂ (f := fun c (_ : c ∈ U) => geometricAt B (classFilter q c)) (σ a c) (ha c hc)
      ((b a).onDist_local (hσ a) (hq a) c hτ)
  exact hmap hF

/-- The height bound and cell constancy, uniform resolution near compact sets of
classes, and a common resolution for nearby translates of a geometric
distribution. -/
theorem centralSupport : CentralSupportStatement.{u,v,s,r} :=
  ⟨heightControl, uniformCells, shiftedCells⟩

end Langlands.Endoscopy.Weighted.Unramified
