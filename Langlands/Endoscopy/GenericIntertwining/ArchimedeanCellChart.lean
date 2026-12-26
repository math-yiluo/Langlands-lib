import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquet
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRefinement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLevelMeasure

/-! # Product coordinates on a refined Jacquet cell -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.CellProduct

open Langlands.RealReductive Langlands.Archimedean
open scoped Pointwise
open private oppositePair_oppositePair from
  Langlands.Representation.Archimedean.CoverOppositeModularIntegrability

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {Q : ParabolicPair P.zeroLevi}

private theorem mem_opposite_iff {g : G} :
    g ∈ P.coverNbar (MonoidHom.id G) ↔ R.cartan g ∈ P.nilradicalSubgroup := by
  constructor
  · intro h
    have hm := Wall.cartan_radical (P := P.oppositePair) (g := g) (by
      rwa [radical, ParabolicPair.coverN_id, ← P.coverNbar_id])
    rwa [ParabolicPair.coverNbar_id, oppositePair_oppositePair] at hm
  · intro h
    have hm := Wall.cartan_radical (P := P) (g := R.cartan g) (by
      rwa [radical, ParabolicPair.coverN_id])
    rwa [R.cartan_cartan] at hm

theorem refinement_opposite_iff (Q : ParabolicPair P.zeroLevi) (g : G) :
    g ∈ (P.refinement Q).coverNbar (MonoidHom.id G) ↔
      ∃ y : P.zeroLeviSubgroup, y ∈ Q.coverNbar (MonoidHom.id P.zeroLeviSubgroup) ∧
        ∃ n : G, n ∈ P.coverNbar (MonoidHom.id G) ∧ (y : G) * n = g := by
  rw [mem_opposite_iff]
  change R.cartan g ∈ ((P.refinement Q).nilradicalSubgroup : Set G) ↔ _
  rw [P.refinement_nilradicalSubgroup]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, n, hn, e⟩
    change (y : G) * n = R.cartan g at e
    refine ⟨P.zeroLevi.cartan y, mem_opposite_iff.mpr (by rwa [P.zeroLevi.cartan_cartan]),
      R.cartan n, mem_opposite_iff.mpr (by rwa [R.cartan_cartan]), ?_⟩
    rw [Wall.Refines.cartan, ← map_mul, e, R.cartan_cartan]
  · rintro ⟨y, hy, n, hn, rfl⟩
    refine Set.mem_mul.mpr ⟨_, ⟨P.zeroLevi.cartan y, mem_opposite_iff.mp hy, rfl⟩,
      R.cartan n, mem_opposite_iff.mp hn, ?_⟩
    rw [Subgroup.subtype_apply, Wall.Refines.cartan, map_mul]

variable [MeasurableSpace G] {U : Subgroup G} {V : Subgroup P.zeroLeviSubgroup}
  {a : JacquetCell V} {c d : JacquetCell U} {ψ : V →* ℂˣ} {χ : U →* ℂˣ}

/-- Opposite radicals and representatives of a parabolic refinement. -/
structure Opposites (Q : ParabolicPair P.zeroLevi) (a : JacquetCell V)
    (c d : JacquetCell U) : Prop where
  inner : a.opp = Q.coverNbar (MonoidHom.id P.zeroLeviSubgroup)
  outer : c.opp = P.coverNbar (MonoidHom.id G)
  full : d.opp = (P.refinement Q).coverNbar (MonoidHom.id G)
  long : d.long = c.long * (a.long : G)

namespace Opposites

variable (h : Opposites Q a c d)
include h

theorem mem_iff (g : G) : g ∈ d.domain ↔ ∃ y : a.domain, ∃ n : c.domain,
    c.long * ((y : P.zeroLeviSubgroup) : G) * c.long⁻¹ * n.val = g := by
  rw [d.mem_domain, h.full, h.long, refinement_opposite_iff]
  constructor
  · rintro ⟨y, hy, n, hn, he⟩
    have hy' : a.long * y * a.long⁻¹ ∈ a.domain := by
      rw [a.mem_domain, h.inner, show a.long⁻¹ * (a.long * y * a.long⁻¹) * a.long = y by group]
      exact hy
    have hn' : d.long * n * d.long⁻¹ ∈ c.domain := by
      rw [c.mem_domain, h.outer, h.long, show c.long⁻¹ *
        (c.long * (a.long : G) * n * (c.long * (a.long : G))⁻¹) * c.long =
        (a.long : G) * n * (a.long : G)⁻¹ by group, P.coverNbar_id]
      rw [P.coverNbar_id] at hn
      have hh := P.oppositePair.inv_mul_mul_mem_nilradicalSubgroup a.long⁻¹ hn
      change ((a.long : G)⁻¹)⁻¹ * n * (a.long : G)⁻¹ ∈ P.oppositePair.nilradicalSubgroup at hh
      rwa [inv_inv] at hh
    refine ⟨⟨_, hy'⟩, ⟨_, hn'⟩, ?_⟩
    change c.long * ((a.long * y * a.long⁻¹ : P.zeroLeviSubgroup) : G) * c.long⁻¹ *
      (d.long * n * d.long⁻¹) = g
    rw [h.long, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    calc
      _ = c.long * (a.long : G) * ((y : G) * n) * (c.long * (a.long : G))⁻¹ := by group
      _ = g := by rw [he]; group
  · rintro ⟨y, n, rfl⟩
    have hy := (a.mem_domain _).mp y.property
    have hn := (c.mem_domain _).mp n.property
    rw [h.inner] at hy
    rw [h.outer, P.coverNbar_id] at hn
    refine ⟨_, hy, _, (P.coverNbar_id.symm ▸
      P.oppositePair.inv_mul_mul_mem_nilradicalSubgroup a.long hn :
        (a.long : G)⁻¹ * (c.long⁻¹ * (n : G) * c.long) * a.long ∈ P.coverNbar (MonoidHom.id G)), ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    group

/-- A character identity on the conjugated inner domain suffices for cell compatibility. -/
theorem product (hχ : ∀ (y : a.domain) (n : U),
    (n : G) = c.long * ((y : P.zeroLeviSubgroup) : G) * c.long⁻¹ →
    χ n = ψ (Subgroup.inclusion a.le y)) : CellProduct a c d ψ χ where
  long := h.long
  inner y := (h.mem_iff _).mpr ⟨y, 1, by simp⟩
  outer n hn := (h.mem_iff _).mpr ⟨1, ⟨n, hn⟩, by simp⟩
  character y := hχ y _ rfl

end Opposites

variable (p : CellProduct a c d ψ χ) (h : Opposites Q a c d)

include h in
theorem chart_surjective : Function.Surjective p.chart := by
  intro g
  obtain ⟨y, n, he⟩ := (h.mem_iff g.val).mp g.property
  exact ⟨(y, n), Subtype.ext he⟩

private def toOpposite (z : d.domain) : P.oppositePair.inducingSubgroup :=
  ⟨c.long⁻¹ * (z : G) * c.long, by
    obtain ⟨y, n, e⟩ := (h.mem_iff z.val).mp z.property
    rw [← e, show c.long⁻¹ * (c.long * ((y : P.zeroLeviSubgroup) : G) * c.long⁻¹ * (n : G)) *
      c.long = ((y : P.zeroLeviSubgroup) : G) * (c.long⁻¹ * (n : G) * c.long) by group]
    exact P.oppositePair.inducingSubgroup.mul_mem
      (P.oppositePair.leviSubgroup_le_inducingSubgroup (y : P.zeroLeviSubgroup).property.1)
      (P.oppositePair.nilradicalSubgroup_le_inducingSubgroup
        (by rw [← P.coverNbar_id, ← h.outer, ← c.mem_domain]; exact n.property))⟩

private theorem levi_chart (t : a.domain × c.domain) :
    (P.oppositePair.inducingLevi (toOpposite h (p.chart t)) : G) =
      ((t.1 : P.zeroLeviSubgroup) : G) := by
  refine P.oppositePair.inducingLevi_eq (t.1 : P.zeroLeviSubgroup).property.1
    (n := c.long⁻¹ * (t.2 : G) * c.long) ?_ ?_
  · rw [← P.coverNbar_id, ← h.outer, ← c.mem_domain]
    exact t.2.property
  · change _ = c.long⁻¹ * (c.long * ((t.1 : P.zeroLeviSubgroup) : G) * c.long⁻¹ *
      (t.2 : G)) * c.long
    group

include h in
theorem chart_injective : Function.Injective p.chart := by
  intro s t e
  have he : s.1 = t.1 := by
    apply Subtype.ext
    apply Subtype.ext
    rw [← levi_chart p h s, ← levi_chart p h t, e]
  refine Prod.ext he ?_
  change (⟨_, p.inner s.1⟩ : d.domain) * Subgroup.inclusion p.outer s.2 =
    (⟨_, p.inner t.1⟩ : d.domain) * Subgroup.inclusion p.outer t.2 at e
  rw [he] at e
  have hh := congrArg Subtype.val (mul_left_cancel e)
  exact Subtype.ext hh

private def splitting : a.domain × c.domain ≃ d.domain :=
  Equiv.ofBijective p.chart ⟨p.chart_injective h, p.chart_surjective h⟩

private theorem fst_coe (z : d.domain) :
    (((p.splitting h).symm z).1.val : G) = (P.oppositePair.inducingLevi (toOpposite h z) : G) := by
  have he := p.levi_chart h ((p.splitting h).symm z)
  rw [show p.chart ((p.splitting h).symm z) = z from (p.splitting h).apply_symm_apply z] at he
  exact he.symm

private theorem snd_coe (z : d.domain) :
    (((p.splitting h).symm z).2 : G) =
      (c.long * (((p.splitting h).symm z).1.val : G) * c.long⁻¹)⁻¹ * (z : G) := by
  apply (eq_inv_mul_iff_mul_eq).mpr
  exact congrArg Subtype.val ((p.splitting h).apply_symm_apply z)

theorem continuous_chart : Continuous p.chart := by
  apply continuous_induced_rng.mpr
  change Continuous (fun t : a.domain × c.domain =>
    c.long * ((t.1 : P.zeroLeviSubgroup) : G) * c.long⁻¹ * (t.2 : G))
  exact ((continuous_const.mul (continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_fst))).mul continuous_const).mul
    (continuous_subtype_val.comp continuous_snd)

/-- Product coordinates with inverse obtained from the opposite Levi projection. -/
def homeomorph : a.domain × c.domain ≃ₜ d.domain where
  toEquiv := p.splitting h
  continuous_toFun := p.continuous_chart
  continuous_invFun := by
    have hc : Continuous (fun z => (((p.splitting h).symm z).1.val : G)) := by
      simp_rw [p.fst_coe h]
      exact continuous_subtype_val.comp (P.oppositePair.continuous_inducingLevi.comp
        ((continuous_const.mul continuous_subtype_val).mul continuous_const |>.subtype_mk _))
    apply Continuous.prodMk
    · exact continuous_induced_rng.mpr (continuous_induced_rng.mpr hc)
    · apply continuous_induced_rng.mpr
      change Continuous (fun z => (((p.splitting h).symm z).2 : G))
      simp_rw [p.snd_coe h]
      exact ((continuous_const.mul hc).mul continuous_const).inv.mul continuous_subtype_val

theorem fst_mul (z w : d.domain) :
    ((p.homeomorph h).symm (z*w)).1 = ((p.homeomorph h).symm z).1 * ((p.homeomorph h).symm w).1 := by
  have he : toOpposite h (z*w) = toOpposite h z * toOpposite h w := by
    apply Subtype.ext
    change c.long⁻¹ * ((z*w : d.domain) : G) * c.long =
      (c.long⁻¹ * (z : G) * c.long) * (c.long⁻¹ * (w : G) * c.long)
    rw [Subgroup.coe_mul]
    group
  apply Subtype.ext
  apply Subtype.ext
  change (((p.splitting h).symm (z*w)).1.val : G) =
    (((p.splitting h).symm z).1.val : G) * (((p.splitting h).symm w).1.val : G)
  rw [p.fst_coe h, p.fst_coe h, p.fst_coe h, he, map_mul, Subgroup.coe_mul]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.CellProduct
