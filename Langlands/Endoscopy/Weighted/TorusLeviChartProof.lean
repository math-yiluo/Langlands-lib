import Langlands.Endoscopy.Weighted.TorusLeviChart
import Langlands.Endoscopy.Weighted.PlacedFixedCenterProof
import Langlands.Endoscopy.Weighted.RealDualTorusProof

/-! # Fixed centres and real directions in a common Levi chart -/

namespace Langlands.Endoscopy.Weighted

open Nonstandard Multiplicative Submodule

section Directions

variable {D H : BasedDatum.{0,0,0}}

/-- Real directions of the image of a subgroup under a closed embedding of
dual tori, given by a surjection `π` of character lattices: they are the
directions of the subgroup, restricted along `π`. -/
theorem torusDirections_map_dualProjection (π : D.Y →+ H.Y) (hπ : Function.Surjective π)
    (S : Subgroup (DualTorus H)) :
    torusDirections D (S.map (dualProjection (D := H) (E := D) π)) =
      (torusDirections H S).map (restrictDirections (D := H) (B := D) π) := by
  ext v
  constructor
  · intro hv
    have hker : π.ker ≤ v.ker := by
      intro y hy
      rw [AddMonoidHom.mem_ker] at hy ⊢
      apply hv y
      rintro _ ⟨s, -, rfl⟩
      change s (ofAdd (π y)) = 1
      rw [hy, ofAdd_zero, map_one]
    let w := π.liftOfSurjective hπ ⟨v, hker⟩
    have hw (y : D.Y) : w (π y) = v y :=
      AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
    refine ⟨w, ?_, AddMonoidHom.ext hw⟩
    intro z hz
    obtain ⟨y, rfl⟩ := hπ z
    rw [hw]
    apply hv y
    rintro _ ⟨s, hs, rfl⟩
    exact hz s hs
  · rintro ⟨w, hw, rfl⟩ y hy
    exact hw (π y) fun s hs => hy _ ⟨s, hs, rfl⟩

/-- Directions of the annihilator of an integral span: the real functionals
vanishing on the spanning set. -/
theorem mem_torusDirections_span (G : Set H.Y) (w : DualDirections H) :
    w ∈ torusDirections H (latticeAnnihilator (span ℤ G).toAddSubgroup) ↔
      ∀ y ∈ G, w y = 0 := by
  rw [mem_torusDirections_latticeAnnihilator]
  constructor
  · exact fun h y hy => h y (subset_span hy)
  · intro h y hy
    rw [Submodule.mem_toAddSubgroup] at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact map_zero w
    | add x z _ _ hx hz => rw [map_add, hx, hz, add_zero]
    | smul a x _ hx => rw [map_zsmul, hx, smul_zero]

end Directions

section Standard

variable (H : BasedDatum.{0,0,0}) {Γ : Type} [Group Γ]
  (ρ : Γ →* basedAutomorphisms H.datum H.base)

/-- The standard Levi fixed centre is the annihilator of the action
differences and the selected coroots. -/
theorem standardFixedCenter_eq_latticeAnnihilator (J : Set H.I) :
    standardFixedCenter H ρ J = latticeAnnihilator
      (span ℤ ({z | ∃ (γ : Γ) (y : H.Y), z = y - (ρ γ).val.coweightEquiv.symm y} ∪
        H.datum.coroot '' J)).toAddSubgroup := by
  ext κ
  rw [mem_latticeAnnihilator_span]
  constructor
  · rintro ⟨hc, hf⟩ x (⟨γ, y, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact (dualAction_eq_self_iff H (ρ γ).val κ).mp (hf γ) y
    · exact hc j hj
  · intro h
    exact ⟨fun j hj => h _ (Or.inr ⟨j, hj, rfl⟩),
      fun γ => (dualAction_eq_self_iff H (ρ γ).val κ).mpr fun y => h _ (Or.inl ⟨γ, y, rfl⟩)⟩

/-- The pinned fixed centre is the standard fixed centre for all indices. -/
theorem pinnedFixedCentre_eq_standard_univ :
    LocalDuality.pinnedFixedCentre H ρ = standardFixedCenter H ρ Set.univ := by
  ext κ
  exact ⟨fun h => ⟨fun j _ => h.1 j, h.2⟩, fun h => ⟨fun j => h.1 j trivial, h.2⟩⟩

/-- The simple coroots generate the integral coroot lattice, so the pinned
fixed centre is the standard fixed centre for the simple indices. -/
theorem pinnedFixedCentre_eq_standard_simple :
    LocalDuality.pinnedFixedCentre H ρ = standardFixedCenter H ρ H.simple := by
  ext κ
  constructor
  · exact fun h => ⟨fun j _ => h.1 j, h.2⟩
  · rintro ⟨hs, hf⟩
    refine ⟨fun i => ?_, hf⟩
    have hκ : κ ∈ latticeAnnihilator (span ℤ (H.datum.coroot '' H.base.support)).toAddSubgroup :=
      (mem_latticeAnnihilator_span _ κ).mpr fun _ ⟨j, hj, he⟩ => he ▸ hs j hj
    exact hκ (ofAdd (H.datum.coroot i)) (H.base.coroot_mem_span_int i)

/-- Directions of the full fixed centre: the directions of a standard Levi
fixed centre that are killed by every coroot. -/
theorem mem_torusDirections_pinned (J : Set H.I) (w : DualDirections H) :
    w ∈ torusDirections H (LocalDuality.pinnedFixedCentre H ρ) ↔
      w ∈ torusDirections H (standardFixedCenter H ρ J) ∧ ∀ i, w (H.datum.coroot i) = 0 := by
  rw [pinnedFixedCentre_eq_standard_univ, standardFixedCenter_eq_latticeAnnihilator,
    standardFixedCenter_eq_latticeAnnihilator, mem_torusDirections_span,
    mem_torusDirections_span]
  constructor
  · intro h
    exact ⟨fun y hy => hy.elim (fun hd => h y (Or.inl hd))
        (fun ⟨j, _, he⟩ => h y (Or.inr ⟨j, trivial, he⟩)),
      fun i => h _ (Or.inr ⟨i, trivial, rfl⟩)⟩
  · rintro ⟨h, hc⟩ y (hd | ⟨i, -, rfl⟩)
    · exact h y (Or.inl hd)
    · exact hc i

end Standard

section Chart

variable {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] {M H : TorusPlacedDual D Γ}

namespace TorusLeviChart

variable (c : TorusLeviChart M H)

/-- A point of the torus of `M` kills the coroots of `M` exactly when it kills
the images of the selected simple coroots of `H`. -/
theorem mem_dualCentre_iff (κ : DualTorus M.datum) :
    κ ∈ dualCentre M.datum ↔ ∀ j ∈ c.simple, κ (ofAdd (c.u (H.datum.datum.coroot j))) = 1 := by
  have h₁ : κ ∈ dualCentre M.datum ↔
      κ ∈ latticeAnnihilator (AddSubgroup.closure (Set.range M.datum.datum.coroot)) := by
    rw [← Submodule.span_int_eq_addSubgroupClosure, mem_latticeAnnihilator_span]
    exact ⟨fun h _ ⟨i, hi⟩ => hi ▸ h i, fun h i => h _ ⟨i, rfl⟩⟩
  rw [h₁, c.coroots, ← Submodule.span_int_eq_addSubgroupClosure, mem_latticeAnnihilator_span]
  constructor
  · exact fun h j hj => h _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  · rintro h _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact h j hj

/-- Transport by the chart identifies the fixed points of the two actions. -/
theorem fixed_iff (κ : DualTorus M.datum) (γ : Γ) :
    dualAction M.datum (M.action γ).val κ = κ ↔
      dualAction H.datum (H.action γ).val
        (dualProjection (D := M.datum) (E := H.datum) c.u.toAddMonoidHom κ) =
        dualProjection (D := M.datum) (E := H.datum) c.u.toAddMonoidHom κ := by
  rw [dualAction_eq_self_iff, dualAction_eq_self_iff]
  have he (y : H.datum.Y) : c.u (y - (H.action γ).val.coweightEquiv.symm y) =
      c.u y - (M.action γ).val.coweightEquiv.symm (c.u y) := by
    rw [map_sub, c.equivariant]
  constructor
  · intro h y
    change κ (ofAdd (c.u (y - (H.action γ).val.coweightEquiv.symm y))) = 1
    rw [he]
    exact h (c.u y)
  · intro h y
    have hy := h (c.u.symm y)
    change κ (ofAdd (c.u (c.u.symm y - (H.action γ).val.coweightEquiv.symm (c.u.symm y)))) = 1
      at hy
    rwa [he, AddEquiv.apply_symm_apply] at hy

/-- A point of the torus of `M` lies in its pinned fixed centre exactly when
its transport lies in the standard Levi fixed centre of `H`. -/
theorem mem_pinned_iff (κ : DualTorus M.datum) :
    κ ∈ LocalDuality.pinnedFixedCentre M.datum M.action ↔
      dualProjection (D := M.datum) (E := H.datum) c.u.toAddMonoidHom κ ∈
        standardFixedCenter H.datum H.action c.simple := by
  change (κ ∈ dualCentre M.datum ∧ _) ↔ (_ ∧ _)
  rw [c.mem_dualCentre_iff]
  exact and_congr Iff.rfl (forall_congr' fun γ => c.fixed_iff κ γ)

/-- The chart carries the pinned fixed centre of `M` onto the standard Levi
fixed centre of `H`. -/
theorem map_pinned :
    (LocalDuality.pinnedFixedCentre M.datum M.action).map
        (dualProjection (D := M.datum) (E := H.datum) c.u.toAddMonoidHom) =
      standardFixedCenter H.datum H.action c.simple := by
  apply le_antisymm
  · rintro _ ⟨κ, hκ, rfl⟩
    exact (c.mem_pinned_iff κ).mp hκ
  · intro τ hτ
    let κ := dualProjection (D := H.datum) (E := M.datum) c.u.symm.toAddMonoidHom τ
    have hκ : dualProjection (D := M.datum) (E := H.datum) c.u.toAddMonoidHom κ = τ := by
      refine MonoidHom.ext fun y => ?_
      change τ (ofAdd (c.u.symm (c.u y.toAdd))) = τ y
      rw [AddEquiv.symm_apply_apply]
      rfl
    exact ⟨κ, (c.mem_pinned_iff κ).mpr (hκ ▸ hτ), hκ⟩

/-- Restriction along the ambient characters of `M` factors through the chart. -/
theorem dualProjection_comp :
    (dualProjection (D := H.datum) (E := D) H.placement.characters).comp
        (dualProjection (D := M.datum) (E := H.datum) c.u.toAddMonoidHom) =
      dualProjection (D := M.datum) (E := D) M.placement.characters := by
  refine MonoidHom.ext fun κ => MonoidHom.ext fun y => ?_
  change κ (ofAdd (c.u (H.placement.characters y.toAdd))) =
    κ (ofAdd (M.placement.characters y.toAdd))
  rw [c.common]

/-- The placed fixed centre of `M` is the image of the standard Levi fixed
centre of `H`. -/
theorem fixed_eq :
    M.fixed = (standardFixedCenter H.datum H.action c.simple).map
      (dualProjection (D := H.datum) (E := D) H.placement.characters) := by
  rw [← c.map_pinned, Subgroup.map_map, c.dualProjection_comp]
  rfl

end TorusLeviChart

end Chart

/-- The common Levi chart gives a Levi centre pair, the coroot equations cut
the fixed centre of `H` out of that of `M`, and the same holds for the real
directions. -/
theorem torusLeviChart.{u} (D : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] [Finite Γ]
    (E : Type u) [AddCommGroup E] [Module ℝ E] : TorusLeviChartStatement D Γ E := by
  intro M H c
  have hM := c.fixed_eq
  have hH : H.fixed = (standardFixedCenter H.datum H.action H.datum.simple).map
      (dualProjection (D := H.datum) (E := D) H.placement.characters) := by
    rw [← pinnedFixedCentre_eq_standard_simple]
    rfl
  refine ⟨⟨H.datum, H.placement.characters, H.placement.onto, Γ, inferInstance, inferInstance,
    H.action, c.simple, c.subset, c.stable, hM, hH⟩, ?_, ?_⟩
  · -- the coroot equations
    intro Φ hΦ
    have hH' : H.fixed = (LocalDuality.pinnedFixedCentre H.datum H.action).map
        (dualProjection (D := H.datum) (E := D) H.placement.characters) := rfl
    rw [hH', hM]
    apply le_antisymm
    · rintro _ ⟨τ, hτ, rfl⟩
      refine ⟨⟨τ, ⟨fun j _ => hτ.1 j, hτ.2⟩, rfl⟩, ?_⟩
      rw [← Submodule.span_int_eq_addSubgroupClosure]
      refine (mem_latticeAnnihilator_span Φ _).mpr fun x hx => ?_
      obtain ⟨i, hi⟩ : H.placement.characters x ∈ Set.range H.datum.datum.coroot :=
        hΦ ▸ ⟨x, hx, rfl⟩
      change τ (ofAdd (H.placement.characters x)) = 1
      rw [← hi]
      exact hτ.1 i
    · rintro t ⟨⟨τ, hτ, rfl⟩, ht⟩
      refine ⟨τ, ⟨fun i => ?_, hτ.2⟩, rfl⟩
      rw [← Submodule.span_int_eq_addSubgroupClosure] at ht
      replace ht := (mem_latticeAnnihilator_span Φ _).mp ht
      obtain ⟨x, hx, he⟩ : H.datum.datum.coroot i ∈ H.placement.characters '' Φ :=
        hΦ ▸ ⟨i, rfl⟩
      rw [← he]
      exact ht x hx
  · -- real directions
    intro h r R hR hr
    let πM := M.placement.characters
    let πH := H.placement.characters
    let TM := torusDirections M.datum (LocalDuality.pinnedFixedCentre M.datum M.action)
    have hDM : torusDirections D M.fixed = TM.map (restrictDirections (D := M.datum) (B := D) πM) :=
      torusDirections_map_dualProjection πM M.placement.onto _
    have hDH : torusDirections D H.fixed =
        (torusDirections H.datum (LocalDuality.pinnedFixedCentre H.datum H.action)).map
          (restrictDirections (D := H.datum) (B := D) πH) :=
      torusDirections_map_dualProjection πH H.placement.onto _
    have hStd : torusDirections H.datum (standardFixedCenter H.datum H.action c.simple) =
        TM.map (restrictDirections (D := M.datum) (B := H.datum) c.u.toAddMonoidHom) := by
      rw [← c.map_pinned]
      exact torusDirections_map_dualProjection _ c.u.surjective _
    have hinj : ∀ a b : DualDirections M.datum, a.comp πM = b.comp πM → a = b := by
      intro a b hab
      refine AddMonoidHom.ext fun z => ?_
      obtain ⟨y, rfl⟩ := M.placement.onto z
      exact DFunLike.congr_fun hab y
    have hcomp (w : DualDirections M.datum) : (w.comp c.u.toAddMonoidHom).comp πH = w.comp πM := by
      refine AddMonoidHom.ext fun y => ?_
      change w (c.u (πH y)) = w (πM y)
      rw [c.common]
    have ha : R.map r = TM := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' : h x ∈ torusDirections D M.fixed := hR ▸ ⟨x, hx, rfl⟩
        rw [hDM] at hx'
        obtain ⟨w', hw', he⟩ := hx'
        have : r x = w' := hinj _ _ ((hr x hx).trans he.symm)
        rw [this]
        exact hw'
      · intro hw
        have hw' : restrictDirections (D := M.datum) (B := D) πM w ∈
            torusDirections D M.fixed := by
          rw [hDM]
          exact ⟨w, hw, rfl⟩
        rw [← hR] at hw'
        obtain ⟨x, hx, he⟩ := hw'
        exact ⟨x, hx, hinj _ _ ((hr x hx).trans he)⟩
    refine ⟨ha, ?_⟩
    ext v
    constructor
    · rintro ⟨x, ⟨hxR, hxc⟩, rfl⟩
      rw [hDH]
      refine ⟨(r x).comp c.u.toAddMonoidHom, ?_, ?_⟩
      · refine (mem_torusDirections_pinned H.datum H.action c.simple _).mpr
          ⟨?_, fun i => hxc _ ⟨_, ⟨i, rfl⟩, rfl⟩⟩
        rw [hStd]
        exact ⟨r x, ha ▸ ⟨x, hxR, rfl⟩, rfl⟩
      · exact (hcomp (r x)).trans (hr x hxR)
    · intro hv
      rw [hDH] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      obtain ⟨hwS, hwc⟩ := (mem_torusDirections_pinned H.datum H.action c.simple _).mp hw
      rw [hStd] at hwS
      obtain ⟨w', hw', rfl⟩ := hwS
      rw [← ha] at hw'
      obtain ⟨x, hx, rfl⟩ := hw'
      refine ⟨x, ⟨hx, ?_⟩, ?_⟩
      · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact hwc i
      · exact (hr x hx).symm.trans (hcomp (r x)).symm

end Langlands.Endoscopy.Weighted
