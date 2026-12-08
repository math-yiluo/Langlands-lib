import Langlands.Shimura.SplitLevelTower

/-! # Sublevels with a fixed factor of a product level -/

noncomputable section

namespace Langlands.Shimura.CompactOpenLevel

variable {G H J : Type*} [Group G] [Group H] [Group J]
variable [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace J]
variable (e : G ≃ₜ* H × J)

/-- The compact open image of a level under the projection to the second factor. -/
def awayProjectionLevel (V : CompactOpenLevel G) : CompactOpenLevel J where
  openSubgroup :=
    { toSubgroup := V.subgroup.map ((MonoidHom.snd H J).comp e.toMonoidHom)
      isOpen' := (isOpenMap_snd.comp e.toHomeomorph.isOpenMap) _ V.openSubgroup.isOpen }
  isCompact := V.isCompact.image (continuous_snd.comp e.continuous)

/-- A sublevel of a product containing the full first factor is the product of
that factor with its projection to the second factor. -/
theorem eq_transport_prod_awayProjectionLevel {K : CompactOpenLevel H} {U : CompactOpenLevel J}
    {V : CompactOpenLevel G} (hV : V.subgroup ≤ (transport e.symm (prod K U)).subgroup)
    (hK : ∀ k ∈ K.subgroup, factorHom e k ∈ V.subgroup) :
    V = transport e.symm (prod K (awayProjectionLevel e V)) := by
  apply CompactOpenLevel.ext
  ext g
  change g ∈ V.subgroup ↔ g ∈ (transport e.symm (prod K (awayProjectionLevel e V))).subgroup
  rw [mem_transport_symm_prod]
  constructor
  · intro hg
    exact ⟨(mem_transport_symm_prod (e := e)).mp (hV hg) |>.1, ⟨g, hg, rfl⟩⟩
  · rintro ⟨hg, x, hx, hxg⟩
    change (e x).2 = (e g).2 at hxg
    have hl := (mem_transport_symm_prod (e := e)).mp (hV hx) |>.1
    let k := (e g).1 * (e x).1⁻¹
    have hk : k ∈ K.subgroup := K.subgroup.mul_mem hg (K.subgroup.inv_mem hl)
    have heq : factorHom e k * x = g := by
      apply e.injective
      rw [map_mul, factorHom_apply, e.apply_symm_apply]
      exact Prod.ext (by simp [k]) (by simpa using hxg)
    rw [← heq]
    exact V.subgroup.mul_mem (hK k hk) hx

/-- Inclusion in the product levels with the same first factor. -/
theorem transport_prod_le_of_le (K : CompactOpenLevel H) {U V : CompactOpenLevel J}
    (hVU : V.subgroup ≤ U.subgroup) :
    (transport e.symm (prod K V)).subgroup ≤ (transport e.symm (prod K U)).subgroup := by
  intro g hg
  obtain ⟨h₁, h₂⟩ := (mem_transport_symm_prod (e := e)).mp hg
  exact (mem_transport_symm_prod (e := e)).mpr ⟨h₁, hVU h₂⟩

/-- Relative normality at levels with the same first factor is equivalent
to relative normality in the second factor. -/
theorem normal_subgroupOf_transport_prod_iff (K : CompactOpenLevel H) (U V : CompactOpenLevel J) :
    ((transport e.symm (prod K V)).subgroup.subgroupOf
      (transport e.symm (prod K U)).subgroup).Normal ↔ (V.subgroup.subgroupOf U.subgroup).Normal := by
  let U' := (transport e.symm (prod K U)).subgroup
  let V' := (transport e.symm (prod K V)).subgroup
  constructor
  · intro h
    constructor
    intro x hx g
    let x' : U' := ⟨awayHom e x, awayHom_mem_transport_symm_prod e K x.property⟩
    let g' : U' := ⟨awayHom e g, awayHom_mem_transport_symm_prod e K g.property⟩
    have hx' : x' ∈ V'.subgroupOf U' :=
      awayHom_mem_transport_symm_prod e K (Subgroup.mem_subgroupOf.mp hx)
    have hm : (g' : G) * x' * (g' : G)⁻¹ ∈ V' := h.conj_mem x' hx' g'
    have hproj := (mem_transport_symm_prod (e := e)).mp hm |>.2
    change (g : J) * x * (g : J)⁻¹ ∈ V.subgroup
    simpa [x', g', awayHom_apply, map_mul, map_inv] using hproj
  · intro h
    constructor
    intro x hx g
    have hx' : (x : G) ∈ V' := hx
    have hg' := (mem_transport_symm_prod (e := e)).mp g.property
    have hxx := (mem_transport_symm_prod (e := e)).mp hx'
    let xj : U.subgroup := ⟨(e x).2, ((mem_transport_symm_prod (e := e)).mp x.property).2⟩
    let gj : U.subgroup := ⟨(e g).2, hg'.2⟩
    have hnorm : (gj : J) * xj * (gj : J)⁻¹ ∈ V.subgroup := h.conj_mem xj hxx.2 gj
    change (g : G) * x * (g : G)⁻¹ ∈ V'
    apply (mem_transport_symm_prod (e := e)).mpr
    rw [map_mul, map_mul, map_inv]
    exact ⟨K.subgroup.mul_mem (K.subgroup.mul_mem hg'.1 hxx.1) (K.subgroup.inv_mem hg'.1), hnorm⟩

end Langlands.Shimura.CompactOpenLevel
