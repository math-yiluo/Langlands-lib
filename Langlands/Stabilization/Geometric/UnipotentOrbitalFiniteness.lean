import Langlands.Stabilization.Geometric.UnipotentOrbit
import Langlands.Stabilization.Geometric.UnipotentPlaceLevel

/-! # From local conjugacy to finiteness of the unipotent orbital indices -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}

namespace GlobalCentralTorus

variable (Z) (j : G.Indices V)

private theorem orbit_subset (x : G.ComponentPoints V j) (z : Z.Points V) (h : Z.domain V j) :
    Z.orbit (Z.domain V) j (Z.embedAt V j z * MulAut.conj h.val x) ⊆
      Z.orbit (Z.domain V) j x := by
  rintro _ ⟨w, g, rfl⟩
  refine ⟨w * z, g * h, ?_⟩
  rw [map_mul, conj_embedAt, map_mul, Subgroup.coe_mul, map_mul, MulAut.mul_apply, mul_assoc]

theorem orbit_eq_of_point {c : ζ.OrbitalClass V} {x : G.Points V} (hx : x ∈ c.val) :
    Z.orbit (Z.domain V) x.1 x.2 = c.val := by
  obtain ⟨_, i, a, _, hc, _⟩ := c.property
  rw [hc] at hx ⊢
  obtain ⟨z,h,rfl⟩ := hx
  refine Set.Subset.antisymm (orbit_subset Z i _ z h) ?_
  have he : Z.embedAt V i z⁻¹ * MulAut.conj (h⁻¹ : Z.domain V i).val
      (Z.embedAt V i z * MulAut.conj h.val a.val) = a.val := by
    rw [map_mul, conj_embedAt, map_inv, inv_mul_cancel_left, Subgroup.coe_inv,
      ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hi := orbit_subset Z i (Z.embedAt V i z * MulAut.conj h.val a.val) z⁻¹ h⁻¹
  rw [he] at hi
  exact hi

/-- A central factor can be chosen to move each conjugator into the
height domain. The factor may be in the full centre of the group. -/
def HeightCorrection (V : Finset (Place F)) : Prop :=
  ∀ (i : G.Indices V) (g : G.ComponentPoints V i),
    ∃ z ∈ Subgroup.center (G.ComponentPoints V i), g * z ∈ Z.domain V i

variable {Z}

theorem HeightCorrection.conjugator (h : Z.HeightCorrection V)
    (x y : G.ComponentPoints V j) (hxy : ∀ v, IsConj (x v) (y v)) :
    ∃ g : Z.domain V j, MulAut.conj g.val x = y := by
  choose g hg using fun v => isConj_iff.mp (hxy v)
  obtain ⟨z, hz, hz'⟩ := h j g
  refine ⟨⟨g * z, hz'⟩, ?_⟩
  change MulAut.conj (g * z) x = y
  rw [map_mul, MulAut.mul_apply, MulAut.conj_apply z, ← Subgroup.mem_center_iff.mp hz,
    mul_inv_cancel_right, MulAut.conj_apply]
  exact funext hg

end GlobalCentralTorus

/-- The local centre realizes all real global character heights at one place. -/
def GlobalKGroup.CentralHeightAt (G : GlobalKGroup F) (v : Place F) : Prop :=
  ∀ i, Function.Surjective fun t : Subgroup.center
    ((G.localGroup v).component ((G.localization v).index i)).points => G.localHeight i v t.val

theorem GlobalKGroup.CentralHeightAt.correction {v : Place F} (hv : G.CentralHeightAt v)
    (Z : GlobalCentralTorus G) (hV : v ∈ V) : Z.HeightCorrection V := by
  have core (i : G.Index) (j : G.Indices V) (e : G.indices V i = j) :
      ∀ g : G.ComponentPoints V j, ∃ z ∈ Subgroup.center (G.ComponentPoints V j),
        g * z ∈ (e ▸ Z.componentDomain V i : Subgroup (G.ComponentPoints V j)) := by
    subst j
    intro g
    let w : V := ⟨v,hV⟩
    obtain ⟨t,ht⟩ := hv i (G.height V i g)⁻¹
    let z : G.ComponentPoints V (G.indices V i) := Function.update 1 w t.val
    have away (a : V) (ha : a ≠ w) : z a = 1 :=
      Function.update_of_ne ha t.val (1 : G.ComponentPoints V (G.indices V i))
    refine ⟨z, Subgroup.mem_center_iff.mpr ?_, ?_⟩
    · intro y
      funext a
      simp only [Pi.mul_apply]
      by_cases ha : a = w
      · subst a
        rw [show z w = t.val from Function.update_self ..]
        exact Subgroup.mem_center_iff.mp t.property _
      · rw [away a ha, one_mul, mul_one]
    · have hz : G.height V i z = (G.height V i g)⁻¹ := by
        change (∏ a : V, G.localHeight i a.val (z a)) = _
        rw [Finset.prod_eq_single w]
        · rw [show z w = t.val from Function.update_self ..]
          exact ht
        · intro a _ ha
          rw [away a ha]
          exact (G.localHeight i a.val).map_one
        · simp
      change G.height V i (g * z) ∈ Z.heightImage i
      rw [map_mul, hz, mul_inv_cancel]
      exact Subgroup.one_mem _
  intro j
  let h : ∃ i, G.indices V i = j := G.onto V j
  exact core h.choose j h.choose_spec

/-- Local unipotent conjugacy representatives at the specified places. -/
structure GlobalKGroup.UnipotentRepresentatives (G : GlobalKGroup F) (V : Finset (Place F)) where
  reps : ∀ (v : V) (i : (G.localGroup v.val).Index),
    Finset ((G.localGroup v.val).component i).points
  covers : ∀ v i x, ((G.localGroup v.val).component i).Unipotent x →
    ∃ y ∈ reps v i, IsConj y x

namespace DistributionBasis

variable {T : GeometricTests ζ V} (D : DistributionBasis ζ V T)

theorem finite_orbital_unipotent (hu : UnipotentOrbitStatement.{u})
    (U : G.UnipotentRepresentatives V) (h : Z.HeightCorrection V) :
    {c : ζ.OrbitalClass V | D.orbital c ∈ D.Γunip}.Finite := by
  let : ∀ v : V, Finite (G.localGroup v.val).Index := fun v => (G.localGroup v.val).finite
  let I := Σ j : G.Indices V, ∀ v : V, ↥(U.reps v (j v))
  let f : I → Set (G.Points V) := fun a =>
    Z.orbit (Z.domain V) a.1 (fun v => (a.2 v).val)
  refine ((Set.finite_range f).preimage
    (Subtype.val_injective (p := fun c => ∃ s : ζ.SS V,
      Z.HasSemisimpleClass (Z.domain V) c s.val)).injOn).subset ?_
  intro c hc
  obtain ⟨j, x, hx, hx'⟩ := ((hu D).1 c).mp hc
  choose y hy hy' using fun v => U.covers v (j v) (x.val v) (hx' v)
  obtain ⟨g,hg⟩ := h.conjugator j y x.val hy'
  refine ⟨⟨j, fun v => ⟨y v, hy v⟩⟩, ?_⟩
  have he : (⟨j, y⟩ : G.Points V) ∈ c.val := by
    rw [← Z.orbit_eq_of_point hx]
    refine ⟨1, g⁻¹, ?_⟩
    change (⟨j, y⟩ : G.Points V) = ⟨j, Z.embedAt V j 1 * MulAut.conj (g⁻¹ : Z.domain V j).val x.val⟩
    rw [map_one, one_mul, ← hg, Subgroup.coe_inv, ← MulAut.mul_apply,
      ← map_mul, inv_mul_cancel, map_one]
    rfl
  exact Z.orbit_eq_of_point he

theorem finite_elliptic_unipotent (hu : UnipotentOrbitStatement.{u})
    (U : G.UnipotentRepresentatives V) (h : Z.HeightCorrection V) : D.ΓellUnip.Finite := by
  refine ((D.finite_orbital_unipotent hu U h).image D.orbital).subset ?_
  rintro _ ⟨⟨c, _, rfl⟩, hc⟩
  exact ⟨c, hc, rfl⟩

end DistributionBasis
end Langlands.Stabilization.Geometric
