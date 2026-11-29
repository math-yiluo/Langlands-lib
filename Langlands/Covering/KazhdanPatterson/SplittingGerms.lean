import Langlands.Covering.KazhdanPatterson.LocalSplitTopology
import Langlands.Covering.KazhdanPatterson.PowerNeighborhoods
import Mathlib.Algebra.Group.Conj

/-! # Local agreement of splittings in a finite-exponent central extension -/

namespace Langlands.KazhdanPatterson

open Filter Set Topology
open scoped Topology

variable {E G : Type*} [Group E] [Group G]
variable {e : ℕ} {π : E →* G}

private theorem lift_pow_eq (hc : π.ker ≤ Subgroup.center E)
    (hk : ∀ z ∈ π.ker, z ^ e = 1) {x y : E} (hxy : π x = π y) : x ^ e = y ^ e := by
  have hker : x / y ∈ π.ker := by simp [hxy]
  have hcomm : Commute (x / y) y := (Subgroup.mem_center_iff.mp (hc hker) y).symm
  simpa only [div_mul_cancel, hk _ hker, one_mul] using hcomm.mul_pow e

/-- Two homomorphisms with the same projection agree near the identity whenever
small elements in the domain have arbitrarily small roots. -/
theorem eventually_eq_lifts_of_powerMapOpenAtOne {A : Type*} [Group A] [TopologicalSpace A]
    (h : PowerMapOpenAtOne A e) (hc : π.ker ≤ Subgroup.center E)
    (hk : ∀ z ∈ π.ker, z ^ e = 1) (s t : A →* E) (hp : π.comp s = π.comp t) :
    s =ᶠ[𝓝 (1 : A)] t := by
  change {a | s a = t a} ∈ 𝓝 (1 : A)
  rw [← h]
  change ∀ᶠ a in 𝓝 (1 : A), s (a ^ e) = t (a ^ e)
  exact Eventually.of_forall fun a => by
    rw [map_pow, map_pow]
    exact lift_pow_eq hc hk (DFunLike.congr_fun hp a)

/-- The agreement subgroup of two such homomorphisms is open. -/
theorem isOpen_eqLocus_of_powerMapOpenAtOne {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] (h : PowerMapOpenAtOne A e) (hc : π.ker ≤ Subgroup.center E)
    (hk : ∀ z ∈ π.ker, z ^ e = 1) (s t : A →* E) (hp : π.comp s = π.comp t) :
    IsOpen (s.eqLocus t : Set A) :=
  (s.eqLocus t).isOpen_of_mem_nhds (g := 1) (eventually_eq_lifts_of_powerMapOpenAtOne h hc hk s t hp)

variable [TopologicalSpace G]

/-- The power-map neighborhood property descends to every open subgroup. -/
theorem PowerMapOpenAtOne.openSubgroup (h : PowerMapOpenAtOne G e) (K : OpenSubgroup G) :
    PowerMapOpenAtOne K e := by
  have hK := K.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : K)
  change Filter.map (Subtype.val : K → G) (𝓝 1) = 𝓝 (1 : G) at hK
  unfold PowerMapOpenAtOne at h ⊢
  apply Filter.map_injective (m := (Subtype.val : K → G)) Subtype.val_injective
  rw [Filter.map_map]
  change Filter.map ((fun g : G => g ^ e) ∘ (Subtype.val : K → G)) (𝓝 1) = _
  rw [← Filter.map_map, hK, h]

private theorem map_nhds_openSubgroup_inclusion {K A : OpenSubgroup G} (h : K ≤ A) :
    Filter.map (Subgroup.inclusion (show K.toSubgroup ≤ A.toSubgroup from h)) (𝓝 (1 : K)) =
      𝓝 (1 : A) := by
  have hK := K.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : K)
  have hA := A.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : A)
  apply Filter.map_injective (m := (Subtype.val : A → G)) Subtype.val_injective
  rw [Filter.map_map]
  change Filter.map (Subtype.val : K → G) (𝓝 1) =
    Filter.map (Subtype.val : A → G) (𝓝 1)
  exact hK.trans hA.symm

variable [IsTopologicalGroup G]

/-- Over an open subgroup, an algebraic splitting has the local conjugation property
if the base power map is locally open and the central kernel is killed by its exponent. -/
def LocalSplitData.ofPowerMapOpenAtOne (h : PowerMapOpenAtOne G e)
    (hc : π.ker ≤ Subgroup.center E) (hk : ∀ z ∈ π.ker, z ^ e = 1)
    (A : OpenSubgroup G) (s : A →* E) (hs : ∀ u : A, π (s u) = u.val) : LocalSplitData π where
  base := A
  lift := s
  projects := hs
  conjugate_range x := by
    let f := (MulAut.conj (π x)).toMonoidHom
    have hf : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
    let C := A ⊓ A.comap f hf
    let i : C →* A := Subgroup.inclusion (show C.toSubgroup ≤ A.toSubgroup from inf_le_left)
    let j : C →* A := (f.comp C.toSubgroup.subtype).codRestrict A.toSubgroup (fun v => v.property.2)
    let l := (MulAut.conj x).toMonoidHom.comp (s.comp i)
    have hp : π.comp l = π.comp (s.comp j) := by
      ext v
      change π (x * s (i v) * x⁻¹) = π (s (j v))
      simp only [map_mul, map_inv, hs]
      rfl
    have hV := eventually_eq_lifts_of_powerMapOpenAtOne (h.openSubgroup C) hc hk l (s.comp j) hp
    change {v : C | l v = s (j v)} ∈ 𝓝 (1 : C) at hV
    refine ⟨i '' {v : C | l v = s (j v)}, ?_, ?_⟩
    · have hi : Filter.map i (𝓝 (1 : C)) = 𝓝 (1 : A) := map_nhds_openSubgroup_inclusion inf_le_left
      rw [← hi]
      exact image_mem_map hV
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨j v, hv.symm⟩

/-- The topology obtained from an open splitting is independent of the splitting. -/
theorem LocalSplitData.topology_eq_of_powerMapOpenAtOne (h : PowerMapOpenAtOne G e)
    (hc : π.ker ≤ Subgroup.center E) (hk : ∀ z ∈ π.ker, z ^ e = 1)
    (D D' : LocalSplitData π) : D.topology = D'.topology := by
  apply IsTopologicalGroup.ext D.isTopologicalGroup D'.isTopologicalGroup
  let C := D.base ⊓ D'.base
  let i : C →* D.base := Subgroup.inclusion (show C.toSubgroup ≤ D.base.toSubgroup from inf_le_left)
  let j : C →* D'.base := Subgroup.inclusion (show C.toSubgroup ≤ D'.base.toSubgroup from inf_le_right)
  have hi : Filter.map i (𝓝 (1 : C)) = 𝓝 (1 : D.base) := map_nhds_openSubgroup_inclusion inf_le_left
  have hj : Filter.map j (𝓝 (1 : C)) = 𝓝 (1 : D'.base) := map_nhds_openSubgroup_inclusion inf_le_right
  have hp : π.comp (D.lift.comp i) = π.comp (D'.lift.comp j) := by
    ext v
    exact (D.projects (i v)).trans (D'.projects (j v)).symm
  have heq := eventually_eq_lifts_of_powerMapOpenAtOne (h.openSubgroup C) hc hk _ _ hp
  rw [D.nhds_one_eq_map_lift, D'.nhds_one_eq_map_lift, ← hi, ← hj, Filter.map_map, Filter.map_map]
  exact Filter.map_congr heq

/-- The kernel of the local projection carries the discrete subspace topology. -/
theorem LocalSplitData.discreteTopology_ker (D : LocalSplitData π) :
    @DiscreteTopology π.ker (@instTopologicalSpaceSubtype E _ D.topology) := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  have h : (Subtype.val : π.ker → E) ⁻¹' range D.lift = {1} := by
    ext u
    constructor
    · rintro ⟨v, hv⟩
      have hu : π u.val = 1 := MonoidHom.mem_ker.mp u.property
      have h1 : v = 1 := Subtype.ext ((D.projects v).symm.trans ((congrArg π hv).trans hu))
      exact Set.mem_singleton_iff.mpr (Subtype.ext (hv.symm.trans (h1 ▸ D.lift.map_one)))
    · rintro rfl
      exact ⟨1, D.lift.map_one⟩
  rw [← h]
  exact D.isOpenEmbedding_lift.isOpen_range.preimage continuous_subtype_val

end Langlands.KazhdanPatterson
