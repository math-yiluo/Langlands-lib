import Langlands.Representation.RealReductive.Vogan.CoinductionKernels

/-! # Removing a split first differential of a pair-module complex -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.HarishChandraPair.ModuleCochainComplex

universe u v w w'

variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}

/-- Exactness at a term, with zero incoming differential in degree zero. -/
def IsExactAt (J : ModuleCochainComplex.{u, v, w} P) (n : ℕ) : Prop :=
  J.boundaries n = LinearMap.ker (J.d n)

/-- A pair-equivariant retraction of the first differential. -/
structure SplitFirstDifferential (J : ModuleCochainComplex.{u, v, w} P) where
  retraction : (J.term 1).Space →ₗ[ℂ] (J.term 0).Space
  intertwines : (J.term 1).Intertwines (J.term 0) retraction
  retract : retraction.comp (J.d 0) = LinearMap.id

theorem exists_splitFirstDifferential {J : ModuleCochainComplex.{u, v, w} P}
    (h₀ : (J.term 0).IsInjective) (hExact : J.IsExactAt 0) :
    Nonempty (SplitFirstDifferential J) := by
  have hInj : Function.Injective (J.d 0) := LinearMap.ker_eq_bot.mp hExact.symm
  have hId : (J.term 0).Intertwines (J.term 0) LinearMap.id :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨r, hr, h⟩ := h₀ (J.term 0) (J.term 1) (J.d 0) LinearMap.id (J.d_intertwines 0) hInj hId
  exact ⟨⟨r, hr, h⟩⟩

namespace SplitFirstDifferential

variable {J : ModuleCochainComplex.{u, v, w} P} (s : SplitFirstDifferential J)

theorem retract_apply (x : (J.term 0).Space) : s.retraction (J.d 0 x) = x :=
  LinearMap.congr_fun s.retract x

/-- The projection onto the kernel of the retraction along the split first differential. -/
def project : (J.term 1).Space →ₗ[ℂ] LinearMap.ker s.retraction :=
  (LinearMap.id - (J.d 0).comp s.retraction).codRestrict _ (fun x => by
    change s.retraction (x - J.d 0 (s.retraction x)) = 0
    rw [map_sub, s.retract_apply, sub_self])

theorem coe_project (x : (J.term 1).Space) :
    ((s.project x : LinearMap.ker s.retraction) : (J.term 1).Space) = x - J.d 0 (s.retraction x) := rfl

theorem project_intertwines :
    (J.term 1).Intertwines (ModuleRep.kerModule s.intertwines) s.project := by
  constructor
  · intro k x
    apply Subtype.ext
    change (s.project ((J.term 1).groupAction k x) : (J.term 1).Space) =
      (J.term 1).groupAction k (s.project x)
    rw [s.coe_project, s.coe_project, s.intertwines.1, (J.d_intertwines 0).1, map_sub]
    rfl
  · intro a x
    apply Subtype.ext
    change (s.project ((J.term 1).lieAction a x) : (J.term 1).Space) =
      (J.term 1).lieAction a (s.project x)
    rw [s.coe_project, s.coe_project, s.intertwines.2, (J.d_intertwines 0).2, map_sub]
    rfl

theorem project_inclusion :
    s.project.comp (LinearMap.ker s.retraction).subtype = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (s.project x : (J.term 1).Space) = x
  rw [s.coe_project, LinearMap.mem_ker.mp x.property, map_zero, sub_zero]

theorem d_one_project (x : (J.term 1).Space) : J.d 1 (s.project x) = J.d 1 x := by
  rw [s.coe_project, map_sub]
  have h := LinearMap.congr_fun (J.d_comp_d 0) (s.retraction x)
  change J.d 1 (J.d 0 (s.retraction x)) = 0 at h
  rw [h, sub_zero]

/-- The complex obtained by discarding the two-term split summand
and starting in the kernel of the retraction. -/
abbrev tail : ModuleCochainComplex.{u, v, w} P where
  term
    | 0 => ModuleRep.kerModule s.intertwines
    | k + 1 => J.term (k + 2)
  d
    | 0 => (J.d 1).comp (LinearMap.ker s.retraction).subtype
    | k + 1 => J.d (k + 2)
  d_intertwines
    | 0 => (J.d_intertwines 1).comp (ModuleRep.kerModule_inclusion s.intertwines)
    | k + 1 => J.d_intertwines (k + 2)
  d_comp_d
    | 0 => by
      change (J.d 2).comp ((J.d 1).comp (LinearMap.ker s.retraction).subtype) = 0
      rw [← LinearMap.comp_assoc, J.d_comp_d 1, LinearMap.zero_comp]
    | k + 1 => J.d_comp_d (k + 2)

theorem tail_injective (h : ∀ k, (J.term k).IsInjective) (k : ℕ) : (s.tail.term k).IsInjective := by
  cases k with
  | succ k => exact h (k + 2)
  | zero =>
    intro X Y a f ha hInj hf
    let b := (LinearMap.ker s.retraction).subtype.comp f
    obtain ⟨g, hg, hgEq⟩ := h 1 X Y a b ha hInj ((ModuleRep.kerModule_inclusion s.intertwines).comp hf)
    refine ⟨s.project.comp g, s.project_intertwines.comp hg, ?_⟩
    change (s.project.comp g).comp a = f
    rw [LinearMap.comp_assoc, hgEq]
    change s.project.comp ((LinearMap.ker s.retraction).subtype.comp f) = f
    rw [← LinearMap.comp_assoc, s.project_inclusion, LinearMap.id_comp]

private theorem range_tail_d_zero :
    LinearMap.range (s.tail.d 0) = LinearMap.range (J.d 1) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(y : LinearMap.ker s.retraction).val, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨s.project y, s.d_one_project y⟩

theorem tail_exact (k : ℕ) (h : J.IsExactAt (k + 1)) : s.tail.IsExactAt k := by
  cases k with
  | zero =>
    change (⊥ : Submodule ℂ (LinearMap.ker s.retraction)) =
      LinearMap.ker ((J.d 1).comp (LinearMap.ker s.retraction).subtype)
    symm
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxCycle : (x : (J.term 1).Space) ∈ LinearMap.ker (J.d 1) := hx
    change LinearMap.range (J.d 0) = LinearMap.ker (J.d 1) at h
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (h.symm ▸ hxCycle)
    have hyZero : y = 0 := by
      rw [← s.retract_apply y, hy]
      exact x.property
    exact Subtype.ext (by rw [← hy, hyZero, map_zero]; rfl)
  | succ k =>
    cases k with
    | zero =>
      change LinearMap.range (s.tail.d 0) = LinearMap.ker (J.d 2)
      rw [s.range_tail_d_zero]
      exact h
    | succ k => exact h

theorem tail_cohomology (k : ℕ) {H : ModuleRep.{u, v, w'} P} (h : J.IsCohomology (k + 1) H) :
    s.tail.IsCohomology k H := by
  cases k with
  | zero =>
    obtain ⟨p, hpSurj, hpKer, hpK, hpL⟩ := h
    let j : LinearMap.ker (s.tail.d 0) →ₗ[ℂ] LinearMap.ker (J.d 1) :=
      ((LinearMap.ker s.retraction).subtype.comp (LinearMap.ker (s.tail.d 0)).subtype).codRestrict _
        (fun x => x.property)
    have hj (x : LinearMap.ker (s.tail.d 0)) : (j x : (J.term 1).Space) = x.val.val := rfl
    have hpBoundary (y : (J.term 0).Space) :
        p ⟨J.d 0 y, by exact LinearMap.congr_fun (J.d_comp_d 0) y⟩ = 0 := by
      apply LinearMap.mem_ker.mp
      rw [hpKer]
      exact ⟨y, rfl⟩
    refine ⟨p.comp j, ?_, ?_, ?_, ?_⟩
    · intro v
      obtain ⟨x, hx⟩ := hpSurj v
      let y : LinearMap.ker (s.tail.d 0) :=
        ⟨s.project x, by
          change J.d 1 (s.project x) = 0
          rw [s.d_one_project]
          exact x.property⟩
      refine ⟨y, ?_⟩
      have hY : j y = x - ⟨J.d 0 (s.retraction x), by
          exact LinearMap.congr_fun (J.d_comp_d 0) (s.retraction x)⟩ :=
        Subtype.ext (s.coe_project x)
      rw [LinearMap.comp_apply, hY, map_sub, hpBoundary, sub_zero, hx]
    · ext y
      constructor
      · intro hy
        have hji : j y ∈ LinearMap.ker p := hy
        rw [hpKer] at hji
        obtain ⟨x, hx⟩ : ∃ x, J.d 0 x = y.val.val := by
          change (j y : (J.term 1).Space) ∈ LinearMap.range (J.d 0) at hji
          rw [hj] at hji
          exact hji
        have hxZero : x = 0 := by
          rw [← s.retract_apply x, hx]
          exact y.val.property
        have hyZero : y = 0 := by
          apply Subtype.ext
          apply Subtype.ext
          change y.val.val = 0
          rw [← hx, hxZero, map_zero]
        exact hyZero ▸ (Submodule.zero_mem _)
      · intro hy
        have hBase : (y : (s.tail.term 0).Space) = 0 := hy
        have hyZero : y = 0 := Subtype.ext hBase
        exact hyZero ▸ (Submodule.zero_mem _)
    · intro a x
      obtain ⟨hZ, hpZ⟩ := hpK a (j x)
      have hZ' : (s.tail.term 0).groupAction a x ∈ LinearMap.ker (s.tail.d 0) := hZ
      exact ⟨hZ', hpZ⟩
    · intro a x
      obtain ⟨hZ, hpZ⟩ := hpL a (j x)
      have hZ' : (s.tail.term 0).lieAction a x ∈ LinearMap.ker (s.tail.d 0) := hZ
      exact ⟨hZ', hpZ⟩
  | succ k =>
    cases k with
    | succ k => exact h
    | zero =>
      obtain ⟨p, hpSurj, hpKer, hpK, hpL⟩ := h
      refine ⟨p, hpSurj, ?_, hpK, hpL⟩
      rw [hpKer]
      change _ = (LinearMap.range (s.tail.d 0)).comap (LinearMap.ker (J.d 2)).subtype
      rw [s.range_tail_d_zero]
      rfl

end SplitFirstDifferential

/-- Removing the split first differential shifts the represented cohomology
by one degree. -/
def CochainSplitDegreeStatement : Prop :=
  ∀ (K : Type u) [Group K] [TopologicalSpace K] (L : Type v) [LieRing L] [LieAlgebra ℂ L]
    (P : HarishChandraPair K L) (J : ModuleCochainComplex.{u, v, w} P)
    (s : SplitFirstDifferential J) (H : ModuleRep.{u, v, w'} P) (k : ℕ),
    J.IsCohomology (k + 1) H → s.tail.IsCohomology k H

theorem cochainSplitDegree : CochainSplitDegreeStatement.{u, v, w, w'} := by
  intro K _ _ L _ _ P J s H k h
  exact s.tail_cohomology k h

#check CochainSplitDegreeStatement

end Langlands.Archimedean.HarishChandraPair.ModuleCochainComplex
