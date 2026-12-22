import Langlands.Stabilization.Geometric.Descent.LocalStableAutomorphisms
import Langlands.Stabilization.Geometric.Descent.UnipotentCoordinates

/-! # The local stable component action on unipotent distributions -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q H : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {T : GeometricTests ζ S}
    (d : LocalDescendant q x k) (D : DistributionBasis ζ S T)

/-- A test on the chosen component, extended by zero to all the others. -/
def TestAt (k : H.Indices S) (f : T.space) : Prop :=
  ∀ l : H.Indices S, l ≠ k → ∀ y : Z.domain S l, f.val ⟨l, y⟩ = 0

/-- Restrict to the chosen component and extend by zero outside the height domain. -/
def componentValue (f : T.space) (y : H.ComponentPoints S k) : ℂ :=
  if h : y ∈ Z.domain S k then f.val ⟨k, ⟨y, h⟩⟩ else 0

/-- Pullback along a tuple of automorphisms realizing stable components. -/
def StablePullback (a : d.stablePairs) (f t : T.space) : Prop :=
  TestAt k f ∧ TestAt k t ∧ ∀ y, componentValue t y = componentValue f (d.stableTransform a y)

/-- Conditions on tests and normalization of the stable unipotent family. -/
structure StableCompatible : Prop where
  represents : ∀ f : T.space, ∃ s, TestAt k s ∧ f - s ∈ D.stablyNull
  tests : ∀ a : d.stablePairs, ∀ f : T.space, TestAt k f → ∃ t, StablePullback d a f t
  inner : ∀ a : d.stablePairs, InnerAtPlaces a.val.2 → ∀ f t : T.space,
    StablePullback d a f t → f - t ∈ D.stablyNull
  preserved : ∀ (a : d.stablePairs) (i : ↥D.Δunip), ∃ b : ↥D.Δunip, ∀ f t,
    StablePullback d a f t → D.stableUnip b f = D.stableUnip i t

namespace StableCompatible

variable {d D} (h : StableCompatible d D)

theorem stableUnip_eq (i : ↥D.Δunip) {f t : T.space} (ht : f - t ∈ D.stablyNull) :
    D.stableUnip i f = D.stableUnip i t := by
  have hz : D.stableUnip i (f - t) = 0 := i.property.2 ht
  rwa [map_sub, sub_eq_zero] at hz

/-- Transport the stable unipotent linear form by the automorphism. -/
def translate (a : d.stablePairs) (i : ↥D.Δunip) : ↥D.Δunip := (h.preserved a i).choose

theorem translate_apply (a : d.stablePairs) (i : ↥D.Δunip) {f t : T.space}
    (ht : StablePullback d a f t) : D.stableUnip (h.translate a i) f = D.stableUnip i t :=
  (h.preserved a i).choose_spec f t ht

theorem translate_eq_iff (a : d.stablePairs) (i b : ↥D.Δunip) : h.translate a i = b ↔
    ∀ f t, StablePullback d a f t → D.stableUnip b f = D.stableUnip i t := by
  constructor
  · rintro rfl f t ht
    exact h.translate_apply a i ht
  · intro hb
    apply D.stableUnip.injective
    ext f
    obtain ⟨s, hs, hs'⟩ := h.represents f
    obtain ⟨t, ht⟩ := h.tests a s hs
    rw [stableUnip_eq _ hs', stableUnip_eq b hs', h.translate_apply a i ht, hb s t ht]

theorem translate_of_mem_ker {a : d.stablePairs} (ha : a ∈ d.stableProjection.ker)
    (i : ↥D.Δunip) : h.translate a i = i :=
  (h.translate_eq_iff a i i).mpr fun f t ht =>
    stableUnip_eq i (h.inner a (d.inner_of_mem_ker ha) f t ht)

theorem translate_one (i : ↥D.Δunip) : h.translate 1 i = i :=
  h.translate_of_mem_ker (Subgroup.one_mem _) i

theorem translate_mul (a b : d.stablePairs) (i : ↥D.Δunip) :
    h.translate (a * b) i = h.translate a (h.translate b i) := by
  apply (h.translate_eq_iff _ _ _).mpr
  intro f t ht
  obtain ⟨s, hs⟩ := h.tests a f ht.1
  rw [h.translate_apply _ _ hs]
  apply h.translate_apply
  refine ⟨hs.2.1, ht.2.1, fun y => ?_⟩
  rw [ht.2.2, hs.2.2, d.stableTransform_mul]

/-- Action before forgetting the rational realizations. -/
def pairAction : d.stablePairs →* Equiv.Perm ↥D.Δunip where
  toFun a :=
    { toFun := h.translate a
      invFun := h.translate a⁻¹
      left_inv := fun i => by rw [← h.translate_mul, inv_mul_cancel, h.translate_one]
      right_inv := fun i => by rw [← h.translate_mul, mul_inv_cancel, h.translate_one] }
  map_one' := Equiv.ext h.translate_one
  map_mul' a b := Equiv.ext (h.translate_mul a b)

theorem ker_le : d.stableProjection.ker ≤ h.pairAction.ker := by
  intro a ha
  exact MonoidHom.mem_ker.mpr (Equiv.ext (h.translate_of_mem_ker ha))

variable (hs : Function.Surjective d.stableProjection)

/-- Stable component action independent of all rational realizations. -/
def action : LocalStableComponents x →* Equiv.Perm ↥D.Δunip :=
  (QuotientGroup.lift _ h.pairAction h.ker_le).comp
    (QuotientGroup.quotientKerEquivOfSurjective d.stableProjection hs).symm.toMonoidHom

theorem action_projection (a : d.stablePairs) (i : ↥D.Δunip) :
    h.action hs (d.stableProjection a) i = h.translate a i := by
  let e := QuotientGroup.quotientKerEquivOfSurjective d.stableProjection hs
  have he : e.symm (d.stableProjection a) = QuotientGroup.mk (s := d.stableProjection.ker) a :=
    e.symm_apply_apply (QuotientGroup.mk a)
  change QuotientGroup.lift _ h.pairAction h.ker_le (e.symm (d.stableProjection a)) i = _
  rw [he]
  rfl

end StableCompatible
end Langlands.Stabilization.Geometric.Descent
