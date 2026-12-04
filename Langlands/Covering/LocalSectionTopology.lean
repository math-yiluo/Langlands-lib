import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Tactic.Group

/-! # The group topology from a section that is multiplicative near the identity

Let `π : E →* G` be a homomorphism onto a topological group `G` and `σ : G → E` a set-theoretic
section of `π`. If `σ (g * h) = σ g * σ h` for `(g, h)` near `(1, 1)` and every conjugation of `E`
commutes with `σ` near `1` (`LocalSectionData`), the images under `σ` of the neighborhoods of `1`
in `G` form a group filter basis of `E`. The resulting group topology on `E` is the unique one for
which `π` is a local homeomorphism and `σ` is continuous at `1` (local multiplicativity forces
`σ 1 = 1`).
-/

namespace Langlands.Covering

open Filter Function Set Topology
open scoped Pointwise Topology

variable {E G : Type*} [Group E] [Group G] [TopologicalSpace G]

/-- The elements `x` of `E` whose conjugation commutes near `1` with a map `σ : G → E`:
`x * σ g * x⁻¹ = σ (π x * g * (π x)⁻¹)` for all `g` in a neighborhood of `1`. -/
def sectionConjSubgroup [IsTopologicalGroup G] (π : E →* G) (σ : G → E) : Subgroup E where
  carrier := {x | ∀ᶠ g in 𝓝 (1 : G), x * σ g * x⁻¹ = σ (π x * g * (π x)⁻¹)}
  one_mem' := by
    show ∀ᶠ g in 𝓝 (1 : G), _
    exact Eventually.of_forall fun g => by simp
  mul_mem' := by
    intro x y hx hy
    change ∀ᶠ g in 𝓝 (1 : G), _ at hx hy
    show ∀ᶠ g in 𝓝 (1 : G), _
    have hc : Tendsto (fun g : G => π y * g * (π y)⁻¹) (𝓝 1) (𝓝 1) :=
      (by fun_prop : Continuous fun g : G => π y * g * (π y)⁻¹).tendsto' 1 1 (by simp)
    filter_upwards [hy, hc.eventually hx] with g hg hg'
    calc x * y * σ g * (x * y)⁻¹ = x * (y * σ g * y⁻¹) * x⁻¹ := by group
      _ = x * σ (π y * g * (π y)⁻¹) * x⁻¹ := by rw [hg]
      _ = σ (π x * (π y * g * (π y)⁻¹) * (π x)⁻¹) := hg'
      _ = σ (π (x * y) * g * (π (x * y))⁻¹) := by
        congr 1
        simp only [map_mul]
        group
  inv_mem' := by
    intro x hx
    change ∀ᶠ g in 𝓝 (1 : G), _ at hx
    show ∀ᶠ g in 𝓝 (1 : G), _
    have hc : Tendsto (fun g : G => (π x)⁻¹ * g * π x) (𝓝 1) (𝓝 1) :=
      (by fun_prop : Continuous fun g : G => (π x)⁻¹ * g * π x).tendsto' 1 1 (by simp)
    filter_upwards [hc.eventually hx] with g hg
    have hg' : x * σ ((π x)⁻¹ * g * π x) * x⁻¹ = σ g := by
      rw [hg]
      congr 1
      group
    rw [← hg', map_inv, inv_inv]
    group

theorem mem_sectionConjSubgroup [IsTopologicalGroup G] {π : E →* G} {σ : G → E} {x : E} :
    x ∈ sectionConjSubgroup π σ ↔ ∀ᶠ g in 𝓝 (1 : G), x * σ g * x⁻¹ = σ (π x * g * (π x)⁻¹) :=
  Iff.rfl

/-- A central element lies in `sectionConjSubgroup π σ` when `σ` is a section of `π`. -/
theorem mem_sectionConjSubgroup_of_forall_commute [IsTopologicalGroup G] {π : E →* G} {σ : G → E}
    (hσ : ∀ g, π (σ g) = g) {x : E} (hx : ∀ y, Commute x y) : x ∈ sectionConjSubgroup π σ := by
  refine Eventually.of_forall fun g => ?_
  have hg : π x * g = g * π x := by
    rw [← hσ g, ← map_mul, ← map_mul, (hx (σ g)).eq]
  rw [(hx (σ g)).eq, hg, mul_inv_cancel_right, mul_inv_cancel_right]

/-- A section `sec` of `π : E →* G` that is multiplicative near `(1, 1)` and commutes near `1`
with every conjugation of `E`. -/
structure LocalSectionData [IsTopologicalGroup G] (π : E →* G) where
  /-- The section. -/
  sec : G → E
  /-- The section lies over the identity of `G`. -/
  projects : ∀ g, π (sec g) = g
  /-- The section is multiplicative on pairs near `(1, 1)`. -/
  eventually_mul : ∀ᶠ p : G × G in 𝓝 ((1 : G), (1 : G)), sec (p.1 * p.2) = sec p.1 * sec p.2
  /-- Every conjugation of `E` commutes with the section near `1`. -/
  sectionConjSubgroup_eq_top : sectionConjSubgroup π sec = ⊤

namespace LocalSectionData

variable [IsTopologicalGroup G] {π : E →* G} (D : LocalSectionData π)

theorem eventually_conj (x : E) :
    ∀ᶠ g in 𝓝 (1 : G), x * D.sec g * x⁻¹ = D.sec (π x * g * (π x)⁻¹) := by
  have hx : x ∈ sectionConjSubgroup π D.sec := D.sectionConjSubgroup_eq_top ▸ Subgroup.mem_top x
  exact hx

theorem exists_mem_nhds_mul :
    ∃ V ∈ 𝓝 (1 : G), ∀ a ∈ V, ∀ b ∈ V, D.sec (a * b) = D.sec a * D.sec b := by
  have h := D.eventually_mul
  rw [Filter.Eventually, nhds_prod_eq] at h
  obtain ⟨V, hV, hsub⟩ := Filter.mem_prod_self_iff.mp h
  exact ⟨V, hV, fun a ha b hb => hsub (mk_mem_prod ha hb)⟩

theorem sec_one : D.sec 1 = 1 := by
  obtain ⟨V, hV, h⟩ := D.exists_mem_nhds_mul
  have h1 := h 1 (mem_of_mem_nhds hV) 1 (mem_of_mem_nhds hV)
  rw [mul_one] at h1
  exact left_eq_mul.mp h1

theorem exists_mem_nhds_inv : ∃ V ∈ 𝓝 (1 : G), ∀ g ∈ V, D.sec g⁻¹ = (D.sec g)⁻¹ := by
  obtain ⟨V, hV, h⟩ := D.exists_mem_nhds_mul
  refine ⟨V ∩ V⁻¹, inter_mem hV (inv_mem_nhds_one G hV), fun g hg => ?_⟩
  have h1 := h g hg.1 g⁻¹ (mem_inv.mp hg.2)
  rw [mul_inv_cancel, D.sec_one] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

/-- Images under the section of neighborhoods of the identity in `G`. -/
@[instance_reducible]
def filterBasis : GroupFilterBasis E where
  sets := {S | ∃ V ∈ 𝓝 (1 : G), S = D.sec '' V}
  nonempty := ⟨D.sec '' univ, univ, univ_mem, rfl⟩
  inter_sets := by
    rintro _ _ ⟨V, hV, rfl⟩ ⟨W, hW, rfl⟩
    exact ⟨D.sec '' (V ∩ W), ⟨V ∩ W, inter_mem hV hW, rfl⟩, image_inter_subset _ _ _⟩
  one' := by
    rintro _ ⟨V, hV, rfl⟩
    exact ⟨1, mem_of_mem_nhds hV, D.sec_one⟩
  mul' := by
    rintro _ ⟨V, hV, rfl⟩
    obtain ⟨N, hN, hmul⟩ := D.exists_mem_nhds_mul
    obtain ⟨W, hW, h1, hWW⟩ := exists_open_nhds_one_mul_subset hV
    refine ⟨D.sec '' (W ∩ N), ⟨W ∩ N, inter_mem (hW.mem_nhds h1) hN, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, hWW (mul_mem_mul ha.1 hb.1), hmul a ha.2 b hb.2⟩
  inv' := by
    rintro _ ⟨V, hV, rfl⟩
    obtain ⟨N, hN, hinv⟩ := D.exists_mem_nhds_inv
    refine ⟨D.sec '' (N ∩ V⁻¹), ⟨N ∩ V⁻¹, inter_mem hN (inv_mem_nhds_one G hV), rfl⟩, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g⁻¹, mem_inv.mp hg.2, hinv g hg.1⟩
  conj' := by
    rintro x _ ⟨V, hV, rfl⟩
    let f (g : G) : G := π x * g * (π x)⁻¹
    have hf : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
    have hfV : f ⁻¹' V ∈ 𝓝 (1 : G) := by
      apply hf.continuousAt.preimage_mem_nhds
      simpa only [f, mul_one, mul_inv_cancel] using hV
    refine ⟨D.sec '' ({g | x * D.sec g * x⁻¹ = D.sec (f g)} ∩ f ⁻¹' V),
      ⟨_, inter_mem (D.eventually_conj x) hfV, rfl⟩, ?_⟩
    rintro _ ⟨g, ⟨hg, hgV⟩, rfl⟩
    exact ⟨f g, hgV, hg.symm⟩

/-- The group topology on `E` for which the images under the section of the neighborhoods of `1`
in `G` form a basis of the neighborhoods of `1` in `E`. -/
@[instance_reducible]
def topology : TopologicalSpace E :=
  D.filterBasis.topology

theorem isTopologicalGroup : @IsTopologicalGroup E D.topology _ :=
  D.filterBasis.isTopologicalGroup

theorem nhds_one_eq_map_sec :
    @nhds E D.topology 1 = Filter.map D.sec (𝓝 (1 : G)) := by
  ext S
  change S ∈ @nhds E D.filterBasis.topology 1 ↔ _
  rw [D.filterBasis.nhds_one_hasBasis.mem_iff, Filter.mem_map]
  constructor
  · rintro ⟨_, ⟨V, hV, rfl⟩, hs⟩
    exact mem_of_superset hV (fun g hg => hs (mem_image_of_mem D.sec hg))
  · intro hS
    exact ⟨D.sec '' (D.sec ⁻¹' S), ⟨D.sec ⁻¹' S, hS, rfl⟩, image_preimage_subset _ _⟩

theorem tendsto_sec : Tendsto D.sec (𝓝 (1 : G)) (@nhds E D.topology 1) := by
  rw [D.nhds_one_eq_map_sec]
  exact tendsto_map

theorem map_projection_nhds_one :
    Filter.map π (@nhds E D.topology 1) = 𝓝 (1 : G) := by
  rw [D.nhds_one_eq_map_sec, Filter.map_map]
  have hp : (π : E → G) ∘ D.sec = id := funext D.projects
  rw [hp, Filter.map_id]

theorem continuous_projection : @Continuous E G D.topology _ π := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  apply continuous_of_continuousAt_one π
  change Filter.map π (𝓝 (1 : E)) ≤ 𝓝 (π 1)
  rw [map_one, D.map_projection_nhds_one]

theorem isOpenMap_projection : @IsOpenMap E G D.topology _ π := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  exact IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr D.map_projection_nhds_one.ge

/-- The projection is a local homeomorphism: it is injective on the range of the section, which
is a neighborhood of `1`, and translates of the interior of this range cover `E`. -/
theorem isLocalHomeomorph_projection : @IsLocalHomeomorph E G D.topology _ π := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  have hR : range D.sec ∈ 𝓝 (1 : E) := by
    rw [D.nhds_one_eq_map_sec, Filter.mem_map, preimage_range]
    exact univ_mem
  let U := interior (range D.sec)
  have hU : IsOpen U := isOpen_interior
  have h1 : (1 : E) ∈ U := mem_interior_iff_mem_nhds.mpr hR
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x => ?_
  let V := (Homeomorph.mulLeft x) '' U
  have hV : IsOpen V := (Homeomorph.mulLeft x).isOpenMap _ hU
  have hx : x ∈ V := ⟨1, h1, mul_one x⟩
  refine ⟨V, hV.mem_nhds hx, IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_⟩
  · exact D.continuous_projection.comp continuous_subtype_val
  · intro y z h
    obtain ⟨u, hu, hyu⟩ := y.property
    obtain ⟨v, hv, hzv⟩ := z.property
    change x * u = y.val at hyu
    change x * v = z.val at hzv
    change π y.val = π z.val at h
    obtain ⟨a, rfl⟩ := interior_subset hu
    obtain ⟨b, rfl⟩ := interior_subset hv
    rw [← hyu, ← hzv, map_mul, map_mul, D.projects, D.projects] at h
    have hab : a = b := mul_left_cancel h
    exact Subtype.ext (hyu.symm.trans (hab ▸ hzv))
  · exact D.isOpenMap_projection.comp hV.isOpenEmbedding_subtypeVal.isOpenMap

/-- A map into `E` that agrees near a point with the section applied to its projection tends
to `1` when its projection does. -/
theorem tendsto_of_eventually_sec_eq {X : Type*} {l : Filter X} {f : X → E}
    (hf : Tendsto (fun x => π (f x)) l (𝓝 1)) (h : ∀ᶠ x in l, D.sec (π (f x)) = f x) :
    Tendsto f l (@nhds E D.topology 1) :=
  (D.tendsto_sec.comp hf).congr' h

end LocalSectionData

/-- In a group topology on `E` for which `π` is continuous and injective on a neighborhood of `1`,
a section `σ` of `π` that tends to `1` in `E` as its argument tends to `1` in `G` determines the
neighborhoods of `1`: they are the sets whose preimage under `σ` is a neighborhood of `1`. -/
theorem nhds_one_eq_map_section [TopologicalSpace E] [IsTopologicalGroup E]
    [IsTopologicalGroup G] {π : E →* G} (hπ : Continuous π) {U : Set E} (hU : U ∈ 𝓝 (1 : E))
    (hinj : InjOn π U) {σ : G → E} (hσ : ∀ g, π (σ g) = g)
    (hσc : Tendsto σ (𝓝 (1 : G)) (𝓝 (1 : E))) :
    𝓝 (1 : E) = Filter.map σ (𝓝 (1 : G)) := by
  refine le_antisymm (fun S hS => ?_) hσc
  rw [Filter.mem_map] at hS
  have hπ1 : Tendsto π (𝓝 (1 : E)) (𝓝 (1 : G)) := by
    simpa only [map_one] using hπ.tendsto (1 : E)
  have h2 : ∀ᶠ y in 𝓝 (1 : E), σ (π y) ∈ U := (hσc.comp hπ1).eventually hU
  have h3 : ∀ᶠ y in 𝓝 (1 : E), σ (π y) ∈ S := hπ1.eventually hS
  filter_upwards [hU, h2, h3] with y hy hy2 hy3
  have hyσ : σ (π y) = y := hinj hy2 hy (hσ (π y))
  rwa [hyσ] at hy3

namespace LocalSectionData

variable [IsTopologicalGroup G] {π : E →* G} (D : LocalSectionData π)

/-- **Uniqueness.** A group topology on `E` for which `π` is a local homeomorphism and the
section tends to `1` in `E` as its argument tends to `1` in `G` (equivalently, since
`sec 1 = 1`, the section is continuous at `1`) is the topology defined by the section. -/
theorem eq_topology {τ : TopologicalSpace E} (hτ : IsTopologicalGroup E)
    (hπ : IsLocalHomeomorph π) (hsec : Tendsto D.sec (𝓝 (1 : G)) (𝓝 (1 : E))) :
    τ = D.topology := by
  obtain ⟨U, hUo, h1, hinj⟩ := hπ.isLocallyInjective 1
  refine IsTopologicalGroup.ext hτ D.isTopologicalGroup ?_
  rw [nhds_one_eq_map_section hπ.continuous (hUo.mem_nhds h1) hinj D.projects hsec,
    D.nhds_one_eq_map_sec]

end LocalSectionData

end Langlands.Covering
