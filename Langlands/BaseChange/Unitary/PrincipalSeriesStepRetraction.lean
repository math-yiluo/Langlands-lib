import Langlands.BaseChange.Unitary.PrincipalSeriesReducedStep

/-!
# Simple steps with a group-valued retraction

Let `B` be Borel data and `s` a Weyl representative with intertwining radical
`U_s = U ∩ s Ū s⁻¹`. Suppose `ρ : G → G` restricts to a retraction of `U` onto `U_s` that is a
homomorphism on `U` with kernel `U ∩ s U s⁻¹`:

* `ρ(u) ∈ U_s` for `u ∈ U`, and `ρ(x) = x` for `x ∈ U_s`;
* `ρ(u v) = ρ(u) ρ(v)` for `u, v ∈ U`;
* `ρ(u) = 1 ↔ s⁻¹ u s ∈ U` for `u ∈ U`.

This is the situation of a simple reflection whose root group need not be commutative: for a
multipliable root `α` the group `U_s = U_α U_{2α}` is a Heisenberg group. Then `U = N U_s` with
`N = U ∩ s U s⁻¹`, and `s⁻¹ (x N x⁻¹) s ⊆ U` for `x ∈ U_s`
(`exists_stepComplement_mul_of_retraction`, `conj_mem_of_stepComplement_of_retraction`): the
hypotheses of `hasSphericalIntegral_of_covariant`. For `n = s n'` with `U_s ⊆ U_n` and
`s U_{n'} s⁻¹ ⊆ U`, the map `(y, c) ↦ s y s⁻¹ c` is a homeomorphism `U_{n'} × U_s ≃ U_n`
(`stepProductEquivOfRetraction`), compatible with `K` when `ρ(U ∩ K) ⊆ K`
(`stepProductEquivOfRetraction_mem_level`).

These generalize the statements of the module `PrincipalSeriesReducedStep` for a coordinate
`κ : G → L` with values in an additive group, which is the case `ρ = e ∘ κ`. They are the
rank-one reductions of Casselman, *The unramified principal series of p-adic groups I. The
spherical function*, Compositio Math. 40 (1980), §3.
-/

noncomputable section

namespace Langlands.BaseChange.Unitary

universe u

namespace PrincipalSeries

namespace BorelData

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}

section Retraction

variable (s : B.WeylRepresentative) (ρ : G → G)
  (hρU : ∀ u ∈ B.borel.U, ρ u ∈ B.intertwiningRadical s)
  (hρid : ∀ x ∈ B.intertwiningRadical s, ρ x = x)
  (hρmul : ∀ u ∈ B.borel.U, ∀ v ∈ B.borel.U, ρ (u * v) = ρ u * ρ v)
  (hρker : ∀ u ∈ B.borel.U, ρ u = 1 ↔ (s.element : G)⁻¹ * u * s.element ∈ B.borel.U)

include hρmul in
theorem retraction_one : ρ 1 = 1 := by
  have h := hρmul 1 B.borel.U.one_mem 1 B.borel.U.one_mem
  rw [mul_one] at h
  exact (mul_eq_left.mp h.symm)

include hρmul in
theorem retraction_inv {u : G} (hu : u ∈ B.borel.U) : ρ u⁻¹ = (ρ u)⁻¹ := by
  have h := hρmul u hu u⁻¹ (B.borel.U.inv_mem hu)
  rw [mul_inv_cancel, retraction_one ρ hρmul] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

include hρU hρid hρmul hρker in
/-- `u ρ(u)⁻¹` lies in `U ∩ s U s⁻¹`. -/
theorem mul_retraction_inv_mem_stepComplement {u : G} (hu : u ∈ B.borel.U) :
    u * (ρ u)⁻¹ ∈ B.stepComplement s := by
  have hρu : ρ u ∈ B.borel.U := (hρU u hu).1
  have hinv : (ρ u)⁻¹ ∈ B.borel.U := B.borel.U.inv_mem hρu
  rw [mem_stepComplement]
  refine ⟨B.borel.U.mul_mem hu hinv, ?_⟩
  rw [← hρker _ (B.borel.U.mul_mem hu hinv), hρmul u hu _ hinv,
    retraction_inv ρ hρmul hρu, hρid _ (hρU u hu), mul_inv_cancel]

include hρU hρid hρmul hρker in
/-- **`U = N U_s`.** -/
theorem exists_stepComplement_mul_of_retraction :
    ∀ u ∈ B.borel.U, ∃ v ∈ B.stepComplement s, ∃ c ∈ B.intertwiningRadical s, u = v * c := by
  intro u hu
  refine ⟨u * (ρ u)⁻¹, mul_retraction_inv_mem_stepComplement s ρ hρU hρid hρmul hρker hu,
    ρ u, hρU u hu, ?_⟩
  rw [inv_mul_cancel_right]

include hρmul hρker in
/-- **`s⁻¹ (x N x⁻¹) s ⊆ U`.** -/
theorem conj_mem_of_stepComplement_of_retraction :
    ∀ x ∈ B.intertwiningRadical s, ∀ v ∈ B.stepComplement s,
      (s.element : G)⁻¹ * (x * v * x⁻¹) * s.element ∈ B.borel.U := by
  intro x hx v hv
  rw [mem_stepComplement] at hv
  have hxU : x ∈ B.borel.U := hx.1
  have hvU := hv.1
  have hxv : x * v ∈ B.borel.U := B.borel.U.mul_mem hxU hvU
  have hmem : x * v * x⁻¹ ∈ B.borel.U := B.borel.U.mul_mem hxv (B.borel.U.inv_mem hxU)
  rw [← hρker _ hmem, hρmul _ hxv _ (B.borel.U.inv_mem hxU), hρmul _ hxU _ hvU,
    (hρker v hvU).mpr hv.2, retraction_inv ρ hρmul hxU, mul_one, mul_inv_cancel]

include hρmul hρker in
theorem retraction_conj_mul {y c : G}
    (hA : (s.element : G) * y * ((s.element : G))⁻¹ ∈ B.borel.U)
    (hy : y ∈ B.borel.U) (hc : c ∈ B.borel.U) :
    ρ ((s.element : G) * y * ((s.element : G))⁻¹ * c) = ρ c := by
  rw [hρmul _ hA _ hc, (hρker _ hA).mpr (by
    have : ((s.element : G))⁻¹ * ((s.element : G) * y * ((s.element : G))⁻¹) *
        s.element = y := by group
    rw [this]; exact hy), one_mul]

include hρU hρid hρmul hρker in
/-- **The product decomposition of an intertwining radical along a simple step.** For
`n = s n'` with `U_s ⊆ U_n` and `s U_{n'} s⁻¹ ⊆ U`, the map `(y, c) ↦ s y s⁻¹ c` is a
homeomorphism `U_{n'} × U_s ≃ U_n`; its inverse is `x ↦ (s⁻¹ x ρ(x)⁻¹ s, ρ(x))`. -/
def stepProductEquivOfRetraction [IsTopologicalGroup G] (hρc : Continuous ρ)
    {n n' : B.WeylRepresentative} (hn : n.element = s.element * n'.element)
    (hsub : ∀ c ∈ B.intertwiningRadical s,
      ((n.element : G))⁻¹ * c * n.element ∈ B.opposite)
    (hsub' : ∀ y ∈ B.intertwiningRadical n',
      (s.element : G) * y * ((s.element : G))⁻¹ ∈ B.borel.U) :
    B.intertwiningRadical n' × B.intertwiningRadical s ≃ₜ B.intertwiningRadical n := by
  have hnG : (n.element : G) = s.element * n'.element := congrArg Subtype.val hn
  have mem_intertwiningRadical_iff' : ∀ {m : B.WeylRepresentative} {x : G},
      x ∈ B.intertwiningRadical m ↔
        x ∈ B.borel.U ∧ ((m.element : G))⁻¹ * x * m.element ∈ B.opposite := by
    intro m x
    change x ∈ B.borel.U ∧ (MulAut.conj (m.element : G)⁻¹) x ∈ B.opposite ↔ _
    rw [MulAut.conj_apply, inv_inv]
  have hfwd : ∀ p : B.intertwiningRadical n' × B.intertwiningRadical s,
      (s.element : G) * p.1 * ((s.element : G))⁻¹ * p.2 ∈ B.intertwiningRadical n := by
    intro p
    rw [mem_intertwiningRadical_iff']
    refine ⟨B.borel.U.mul_mem (hsub' _ p.1.2) p.2.2.1, ?_⟩
    have h1 := (mem_intertwiningRadical_iff'.mp p.1.2).2
    have h2 := hsub _ p.2.2
    have : ((n.element : G))⁻¹ * ((s.element : G) * p.1 * ((s.element : G))⁻¹ * p.2) *
        n.element = (((n'.element : G))⁻¹ * p.1 * n'.element) *
          (((n.element : G))⁻¹ * p.2 * n.element) := by
      rw [hnG]; group
    rw [this]
    exact B.opposite.mul_mem h1 h2
  have hxU : ∀ x : B.intertwiningRadical n, (x : G) ∈ B.borel.U := fun x =>
    (mem_intertwiningRadical_iff'.mp x.2).1
  have hbwd1 : ∀ x : B.intertwiningRadical n,
      ((s.element : G))⁻¹ * ((x : G) * (ρ x)⁻¹) * s.element ∈ B.intertwiningRadical n' := by
    intro x
    have hc := (mem_stepComplement s _).mp
      (mul_retraction_inv_mem_stepComplement s ρ hρU hρid hρmul hρker (hxU x))
    rw [mem_intertwiningRadical_iff']
    refine ⟨hc.2, ?_⟩
    have h1 := (mem_intertwiningRadical_iff'.mp x.2).2
    have h2 := hsub _ ((B.intertwiningRadical s).inv_mem (hρU _ (hxU x)))
    have : ((n'.element : G))⁻¹ *
        (((s.element : G))⁻¹ * ((x : G) * (ρ x)⁻¹) * s.element) * n'.element =
        (((n.element : G))⁻¹ * x * n.element) *
          (((n.element : G))⁻¹ * (ρ x)⁻¹ * n.element) := by
      rw [hnG]; group
    rw [this]
    exact B.opposite.mul_mem h1 h2
  have hρfwd : ∀ p : B.intertwiningRadical n' × B.intertwiningRadical s,
      ρ ((s.element : G) * p.1 * ((s.element : G))⁻¹ * p.2) = p.2 := by
    intro p
    rw [retraction_conj_mul s ρ hρmul hρker (hsub' _ p.1.2) p.1.2.1 p.2.2.1, hρid _ p.2.2]
  exact
    { toFun := fun p => ⟨(s.element : G) * p.1 * ((s.element : G))⁻¹ * p.2, hfwd p⟩
      invFun := fun x => (⟨((s.element : G))⁻¹ * ((x : G) * (ρ x)⁻¹) * s.element,
        hbwd1 x⟩, ⟨ρ x, hρU _ (hxU x)⟩)
      left_inv := by
        intro p
        have hk := hρfwd p
        ext
        · simp only [hk]
          group
        · simp only [hk]
      right_inv := by
        intro x
        apply Subtype.ext
        simp only
        group
      continuous_toFun := by
        apply Continuous.subtype_mk
        fun_prop
      continuous_invFun := by
        have hρx : Continuous fun x : B.intertwiningRadical n => ρ x :=
          hρc.comp continuous_subtype_val
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk hρx _)
        exact (continuous_const.mul (continuous_subtype_val.mul hρx.inv)).mul continuous_const }

theorem stepProductEquivOfRetraction_apply [IsTopologicalGroup G] (hρc : Continuous ρ)
    {n n' : B.WeylRepresentative} (hn : n.element = s.element * n'.element)
    (hsub : ∀ c ∈ B.intertwiningRadical s,
      ((n.element : G))⁻¹ * c * n.element ∈ B.opposite)
    (hsub' : ∀ y ∈ B.intertwiningRadical n',
      (s.element : G) * y * ((s.element : G))⁻¹ ∈ B.borel.U)
    (p : B.intertwiningRadical n' × B.intertwiningRadical s) :
    (stepProductEquivOfRetraction s ρ hρU hρid hρmul hρker hρc hn hsub hsub' p : G) =
      (s.element : G) * p.1 * ((s.element : G))⁻¹ * p.2 := rfl

/-- **Compatibility of the step decomposition with `K`.** -/
theorem stepProductEquivOfRetraction_mem_level [IsTopologicalGroup G]
    (hρK : ∀ u ∈ B.borel.U, u ∈ B.level.subgroup → ρ u ∈ B.level.subgroup)
    (hρc : Continuous ρ) {n n' : B.WeylRepresentative}
    (hn : n.element = s.element * n'.element)
    (hsub : ∀ c ∈ B.intertwiningRadical s,
      ((n.element : G))⁻¹ * c * n.element ∈ B.opposite)
    (hsub' : ∀ y ∈ B.intertwiningRadical n',
      (s.element : G) * y * ((s.element : G))⁻¹ ∈ B.borel.U)
    (p : B.intertwiningRadical n' × B.intertwiningRadical s) :
    (stepProductEquivOfRetraction s ρ hρU hρid hρmul hρker hρc hn hsub hsub' p : G) ∈
        B.level.subgroup ↔
      ((p.1 : G) ∈ B.level.subgroup ∧ (p.2 : G) ∈ B.level.subgroup) := by
  rw [stepProductEquivOfRetraction_apply]
  have hsK : (s.element : G) ∈ B.level.subgroup := s.mem_level
  have hA := hsub' _ p.1.2
  constructor
  · intro hx
    have hxU : (s.element : G) * p.1 * ((s.element : G))⁻¹ * p.2 ∈ B.borel.U :=
      B.borel.U.mul_mem hA p.2.2.1
    have hρx := hρK _ hxU hx
    rw [retraction_conj_mul s ρ hρmul hρker hA p.1.2.1 p.2.2.1, hρid _ p.2.2] at hρx
    refine ⟨?_, hρx⟩
    have hA' : (s.element : G) * p.1 * ((s.element : G))⁻¹ ∈ B.level.subgroup := by
      have := B.level.subgroup.mul_mem hx (B.level.subgroup.inv_mem hρx)
      rwa [mul_inv_cancel_right] at this
    have := B.level.subgroup.mul_mem (B.level.subgroup.mul_mem
      (B.level.subgroup.inv_mem hsK) hA') hsK
    have heq : ((s.element : G))⁻¹ * ((s.element : G) * p.1 * ((s.element : G))⁻¹) *
        s.element = p.1 := by group
    rwa [heq] at this
  · rintro ⟨h1, h2⟩
    exact B.level.subgroup.mul_mem (B.level.subgroup.mul_mem
      (B.level.subgroup.mul_mem hsK h1) (B.level.subgroup.inv_mem hsK)) h2

end Retraction

end BorelData

end PrincipalSeries

end Langlands.BaseChange.Unitary
