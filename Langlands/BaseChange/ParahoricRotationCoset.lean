import Langlands.BaseChange.CyclicInductionParahoricSupport

/-! # The cosets `ζ^{ν s} I_B` of a periodic parahoric subgroup

For a block shape `B` of `n` that is shift-periodic with translation `s` and block shift `t`, the
coset `ζ^{ν s} J0 F (blkOf B)` is the set of `x ∈ GL_n(F)` mapping each lattice of the
composition chain of `B` onto the lattice `ν t` steps further. It is stable under conjugation by
`J0 F (blkOf B)`, which is the invariance used in Waldspurger VI 4 to decompose the support of
the orbital integral of `f^{d,e}_α` into cosets `g' I_{α^e}`. -/

noncomputable section

open ValuativeRel Langlands.GeneralLinear Langlands.BushnellKutzko
open Langlands.BushnellKutzko.SplitTypeJacquet

namespace Langlands.BaseChange

universe u v

namespace ParahoricRotationCoset

open CyclicInductionParahoricSupport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {m : ℕ}
  (B : BlockShape (m + 1)) {s t : ℕ} (hs : s ≤ m + 1) (hper : IsShiftPeriodic B s t)

include hs hper in
/-- `ζ^{ν s}` shifts the composition chain of `B` by `ν t`. -/
theorem shifts_iwahoriRotation_zpow (ν : ℤ) :
    CriticalDerived.Shifts (compositionChain hϖ B) (ν * t)
      (Matrix.GeneralLinearGroup.toLin (iwahoriRotation hϖ m ^ (ν * s))) := by
  have h := (shifts_rotationUnit_pow hϖ B hs hper).zpow ν
  rwa [← zpow_natCast, ← zpow_mul, mul_comm (s : ℤ) ν, ← toLin_iwahoriRotation hϖ m,
    ← map_zpow] at h

/-- An element shifting the composition chain of `B` by `0` lies in `J0 F (blkOf B)`. -/
theorem mem_J0_of_shifts_zero {u : GL (Fin (m + 1)) F}
    (hu : CriticalDerived.Shifts (compositionChain hϖ B) 0 (Matrix.GeneralLinearGroup.toLin u)) :
    u ∈ J0 F (blkOf B) := by
  rw [← toLin_mem_unitFiltration_zero_compositionChain_iff hϖ B u,
    LatticeChain.mem_unitFiltration_zero]
  have h2 := hu.2
  rw [neg_zero] at h2
  exact ⟨hu.1, h2⟩

include hs hper in
/-- `ζ^{-ν s} x ∈ J0 F (blkOf B)` if and only if `x` shifts the composition chain of `B` by
`ν t`. -/
theorem mem_coset_iff_shifts (ν : ℤ) (x : GL (Fin (m + 1)) F) :
    (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * x ∈ J0 F (blkOf B) ↔
      CriticalDerived.Shifts (compositionChain hϖ B) (ν * t) (Matrix.GeneralLinearGroup.toLin x) := by
  have hz := shifts_iwahoriRotation_zpow hϖ B hs hper ν
  constructor
  · intro hx
    have h := hz.mul (shifts_toLin_of_mem_J0 hϖ B hx)
    rwa [add_zero, ← map_mul, mul_inv_cancel_left] at h
  · intro hx
    apply mem_J0_of_shifts_zero hϖ B
    have h := hz.inv.mul hx
    rwa [neg_add_cancel, ← map_inv, ← map_mul] at h

include hs hper in
/-- The coset `ζ^{ν s} J0 F (blkOf B)` is stable under conjugation by `J0 F (blkOf B)`. -/
theorem conj_mem_coset_iff (ν : ℤ) {u : GL (Fin (m + 1)) F} (hu : u ∈ J0 F (blkOf B))
    (x : GL (Fin (m + 1)) F) :
    (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * (u⁻¹ * x * u) ∈ J0 F (blkOf B) ↔
      (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * x ∈ J0 F (blkOf B) := by
  rw [mem_coset_iff_shifts hϖ B hs hper, mem_coset_iff_shifts hϖ B hs hper]
  have hu0 := shifts_toLin_of_mem_J0 hϖ B hu
  constructor
  · intro h
    have h' := (hu0.mul h).mul hu0.inv
    rwa [zero_add, neg_zero, add_zero, ← map_inv, ← map_mul, ← map_mul,
      show u * (u⁻¹ * x * u) * u⁻¹ = x by group] at h'
  · intro h
    have h' := (hu0.inv.mul h).mul hu0
    rwa [neg_zero, zero_add, add_zero, ← map_inv, ← map_mul, ← map_mul] at h'

include hs hper in
/-- For `g = g' u` with `u ∈ J0 F (blkOf B)`, `g^{-1} γ g` lies in `ζ^{ν s} J0 F (blkOf B)` if
and only if `g'^{-1} γ g'` does. -/
theorem conj_mul_mem_coset_iff (ν : ℤ) (γ g' : GL (Fin (m + 1)) F) {u : GL (Fin (m + 1)) F}
    (hu : u ∈ J0 F (blkOf B)) :
    (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * ((g' * u)⁻¹ * γ * (g' * u)) ∈ J0 F (blkOf B) ↔
      (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * (g'⁻¹ * γ * g') ∈ J0 F (blkOf B) := by
  rw [show (g' * u)⁻¹ * γ * (g' * u) = u⁻¹ * (g'⁻¹ * γ * g') * u by group]
  exact conj_mem_coset_iff hϖ B hs hper ν hu _

section Field

variable {E : Type*} [Field E] [Algebra F E] [Module E (Fin (m + 1) → F)]
  [IsScalarTower F E (Fin (m + 1) → F)]

include hs hper in
/-- If `δ ∈ E^×` shifts the composition chain of `B` by `ν t`, then
`ζ^{-ν s} (δ z) ∈ J0 F (blkOf B)` if and only if `z ∈ J0 F (blkOf B)`. -/
theorem scalar_mul_mem_coset_iff (ν : ℤ) (δ : Eˣ)
    (hδ : CriticalDerived.Shifts (compositionChain hϖ B) (ν * t)
      (subfieldUnits F E (Fin (m + 1) → F) δ))
    (z : GL (Fin (m + 1)) F) :
    (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * Matrix.GeneralLinearGroup.toLin.symm
        (subfieldUnits F E (Fin (m + 1) → F) δ * Matrix.GeneralLinearGroup.toLin z) ∈
      J0 F (blkOf B) ↔ z ∈ J0 F (blkOf B) := by
  rw [mem_coset_iff_shifts hϖ B hs hper, MulEquiv.apply_symm_apply]
  constructor
  · intro h
    have h' := hδ.inv.mul h
    rw [neg_add_cancel, inv_mul_cancel_left] at h'
    exact mem_J0_of_shifts_zero hϖ B h'
  · intro hz
    have h' := hδ.mul (shifts_toLin_of_mem_J0 hϖ B hz)
    rwa [add_zero] at h'

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `E`-linear automorphisms commute with the action of `E^×`. -/
theorem commute_subfieldUnits_ofLinearEquiv (g' : (Fin (m + 1) → F) ≃ₗ[E] (Fin (m + 1) → F))
    (δ : Eˣ) :
    Commute (subfieldUnits F E (Fin (m + 1) → F) δ)
      (LinearMap.GeneralLinearGroup.ofLinearEquiv (g'.restrictScalars F)) := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  change (δ : E) • g' v = g' ((δ : E) • v)
  rw [map_smul]

include hs hper in
/-- Waldspurger VI 4, support of the integrand: let `δ ∈ E^×` shift the composition chain of `B`
by `ν t`, let `γ'` commute with `δ`, `γ = δ γ'`, and `g = g' u` with `g'` `E`-linear and
`u ∈ J0 F (blkOf B)`. Then `g^{-1} γ g ∈ ζ^{ν s} J0 F (blkOf B)` if and only if
`g'^{-1} γ' g' ∈ J0 F (blkOf B)`. -/
theorem conj_mem_coset_iff_of_linearEquiv (ν : ℤ) (δ : Eˣ)
    (hδ : CriticalDerived.Shifts (compositionChain hϖ B) (ν * t)
      (subfieldUnits F E (Fin (m + 1) → F) δ))
    (γ' : GL (Fin (m + 1)) F) (g' : (Fin (m + 1) → F) ≃ₗ[E] (Fin (m + 1) → F))
    {u g : GL (Fin (m + 1)) F} (hu : u ∈ J0 F (blkOf B))
    (hg : Matrix.GeneralLinearGroup.toLin g =
      LinearMap.GeneralLinearGroup.ofLinearEquiv (g'.restrictScalars F) *
        Matrix.GeneralLinearGroup.toLin u) :
    (iwahoriRotation hϖ m ^ (ν * s))⁻¹ * (g⁻¹ * Matrix.GeneralLinearGroup.toLin.symm
        (subfieldUnits F E (Fin (m + 1) → F) δ * Matrix.GeneralLinearGroup.toLin γ') * g) ∈
      J0 F (blkOf B) ↔
    (Matrix.GeneralLinearGroup.toLin.symm
        (LinearMap.GeneralLinearGroup.ofLinearEquiv (g'.restrictScalars F)))⁻¹ * γ' *
      Matrix.GeneralLinearGroup.toLin.symm
        (LinearMap.GeneralLinearGroup.ofLinearEquiv (g'.restrictScalars F)) ∈ J0 F (blkOf B) := by
  set G' := Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (g'.restrictScalars F)) with hG'
  have hgG : g = G' * u := by
    apply Matrix.GeneralLinearGroup.toLin.injective
    rw [hg, map_mul, hG', MulEquiv.apply_symm_apply]
  have hcomm : Commute (subfieldUnits F E (Fin (m + 1) → F) δ)
      (Matrix.GeneralLinearGroup.toLin G') := by
    rw [hG', MulEquiv.apply_symm_apply]
    exact commute_subfieldUnits_ofLinearEquiv g' δ
  have hconj : G'⁻¹ * Matrix.GeneralLinearGroup.toLin.symm
        (subfieldUnits F E (Fin (m + 1) → F) δ * Matrix.GeneralLinearGroup.toLin γ') * G' =
      Matrix.GeneralLinearGroup.toLin.symm (subfieldUnits F E (Fin (m + 1) → F) δ *
        Matrix.GeneralLinearGroup.toLin (G'⁻¹ * γ' * G')) := by
    apply Matrix.GeneralLinearGroup.toLin.injective
    rw [MulEquiv.apply_symm_apply, map_mul, map_mul, MulEquiv.apply_symm_apply, map_mul, map_mul,
      map_inv]
    calc (Matrix.GeneralLinearGroup.toLin G')⁻¹ * (subfieldUnits F E (Fin (m + 1) → F) δ *
          Matrix.GeneralLinearGroup.toLin γ') * Matrix.GeneralLinearGroup.toLin G'
        = ((Matrix.GeneralLinearGroup.toLin G')⁻¹ * subfieldUnits F E (Fin (m + 1) → F) δ) *
          Matrix.GeneralLinearGroup.toLin γ' * Matrix.GeneralLinearGroup.toLin G' := by group
      _ = (subfieldUnits F E (Fin (m + 1) → F) δ * (Matrix.GeneralLinearGroup.toLin G')⁻¹) *
          Matrix.GeneralLinearGroup.toLin γ' * Matrix.GeneralLinearGroup.toLin G' := by
        rw [← hcomm.inv_right.eq]
      _ = _ := by group
  rw [hgG, conj_mul_mem_coset_iff hϖ B hs hper ν _ G' hu, hconj,
    scalar_mul_mem_coset_iff hϖ B hs hper ν δ hδ]

/-- If `E^×` normalizes the composition chain of `α^e`, `e` the ramification index of `E/F`, then
`δ = b ϖ_E^ν` (`b` a unit, `ϖ_E` a uniformizer of `E`) shifts it by `ν t`, `t` the number of
blocks of `α`. -/
theorem shifts_subfieldUnits_repeatShape [FiniteDimensional F E] {s' : ℕ} (α : BlockShape s')
    (hN : subfieldRamificationIndex F E * s' = m + 1)
    (hDE : ∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈
      (compositionChain hϖ (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN)).stabilizer)
    {ϖE : subfieldIntegers F E} (hϖE : Irreducible ϖE) (b : (subfieldIntegers F E)ˣ) (ν : ℤ)
    (δ : Eˣ) (hδ : δ = subfieldIntegerUnits E b * subfieldIntegerUnit E hϖE.ne_zero ^ ν) :
    CriticalDerived.Shifts
      (compositionChain hϖ (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN))
      (ν * α.length) (subfieldUnits F E (Fin (m + 1) → F) δ) := by
  set L := compositionChain hϖ (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN)
  have he0 : 0 < subfieldRamificationIndex F E :=
    Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN
  have h := CriticalDerived.Shifts.of_stabilizer (𝓛 := L) ⟨_, hDE δ⟩
  have hval : L.stabilizerValuation ⟨_, hDE δ⟩ = (L.fieldShift E hDE δ).toAdd := rfl
  rw [hval, L.fieldShift_eq_mul_of_factorization E hDE hϖE.ne_zero hδ,
    ← L.subfieldChain_period_eq_shift E hDE hϖE] at h
  have hp := SubfieldChainConjugacy.subfieldChain_period_mul_ramification L hDE
  rw [period_compositionChain, repeatShape_length] at hp
  have hpE : ((L.subfieldChain E hDE).period : ℤ) = α.length := by
    have he' : (subfieldRamificationIndex F E : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
    push_cast at hp
    exact mul_right_cancel₀ he' (by rw [hp]; ring)
  rwa [hpE, mul_comm] at h

end Field

end ParahoricRotationCoset

open ParahoricRotationCoset

/-- Cosets of periodic parahoric subgroups and the support of the integrand of Waldspurger VI 4.
Let `F` be a non-archimedean local field with uniformizer `π`, `n = m + 1`, `ζ` the matrix with
ones on the superdiagonal and `π` in the lower left corner, and `B` a block shape of `n` that is
shift-periodic with translation `s ≤ n` and block shift `t`.

1. `ζ^{-ν s} x ∈ J0 F (blkOf B)` if and only if `x` maps each lattice of the composition chain of
   `B` onto the lattice `ν t` steps further;
2. for `u ∈ J0 F (blkOf B)`, `ζ^{-ν s} u^{-1} x u ∈ J0 F (blkOf B)` if and only if
   `ζ^{-ν s} x ∈ J0 F (blkOf B)`;
3. if `E/F` is a finite extension with ramification index `e`, acting `F`-linearly on `F^n`, `α`
   is a block shape of `s'` with `e s' = n` and `t'` blocks, and `E^×` normalizes the composition
   chain of `α^e`, then `δ = b ϖ_E^ν` (`b` a unit, `ϖ_E` a uniformizer of `E`) shifts that chain
   by `ν t'`;
4. if `E` acts `F`-linearly on `F^n`, `δ ∈ E^×` shifts the composition chain of `B` by `ν t`, and
   `g = g' u` with `g'` `E`-linear and `u ∈ J0 F (blkOf B)`, then
   `ζ^{-ν s} g^{-1} δ γ' g ∈ J0 F (blkOf B)` if and only if `g'^{-1} γ' g' ∈ J0 F (blkOf B)`. -/
def ParahoricRotationCosetStatement : Prop :=
  (∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (π : 𝒪[F]) (hπ : Irreducible π) (m : ℕ)
      (B : BlockShape (m + 1)) (s t : ℕ), s ≤ m + 1 → IsShiftPeriodic B s t →
      ∀ (ν : ℤ) (x : GL (Fin (m + 1)) F),
      ((iwahoriRotation hπ m ^ (ν * s))⁻¹ * x ∈ J0 F (blkOf B) ↔
        CriticalDerived.Shifts (compositionChain hπ B) (ν * t)
          (Matrix.GeneralLinearGroup.toLin x))) ∧
  (∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (π : 𝒪[F]) (hπ : Irreducible π) (m : ℕ)
      (B : BlockShape (m + 1)) (s t : ℕ), s ≤ m + 1 → IsShiftPeriodic B s t →
      ∀ (ν : ℤ) (u : GL (Fin (m + 1)) F), u ∈ J0 F (blkOf B) → ∀ x : GL (Fin (m + 1)) F,
      ((iwahoriRotation hπ m ^ (ν * s))⁻¹ * (u⁻¹ * x * u) ∈ J0 F (blkOf B) ↔
        (iwahoriRotation hπ m ^ (ν * s))⁻¹ * x ∈ J0 F (blkOf B))) ∧
  (∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (π : 𝒪[F]) (hπ : Irreducible π) (m : ℕ)
      (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E]
      [Module E (Fin (m + 1) → F)] [IsScalarTower F E (Fin (m + 1) → F)]
      (s' : ℕ) (α : BlockShape s') (hN : subfieldRamificationIndex F E * s' = m + 1),
      (∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈
        (compositionChain hπ (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN)).stabilizer) →
      ∀ (ϖE : subfieldIntegers F E) (hϖE : Irreducible ϖE) (b : (subfieldIntegers F E)ˣ) (ν : ℤ)
        (δ : Eˣ), δ = subfieldIntegerUnits E b * subfieldIntegerUnit E hϖE.ne_zero ^ ν →
      CriticalDerived.Shifts
        (compositionChain hπ (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN))
        (ν * α.length) (subfieldUnits F E (Fin (m + 1) → F) δ)) ∧
  (∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (π : 𝒪[F]) (hπ : Irreducible π) (m : ℕ)
      (B : BlockShape (m + 1)) (s t : ℕ), s ≤ m + 1 → IsShiftPeriodic B s t →
      ∀ (E : Type v) [Field E] [Algebra F E]
        [Module E (Fin (m + 1) → F)] [IsScalarTower F E (Fin (m + 1) → F)] (ν : ℤ) (δ : Eˣ),
      CriticalDerived.Shifts (compositionChain hπ B) (ν * t)
        (subfieldUnits F E (Fin (m + 1) → F) δ) →
      ∀ (γ' : GL (Fin (m + 1)) F) (g' : (Fin (m + 1) → F) ≃ₗ[E] (Fin (m + 1) → F))
        (u g : GL (Fin (m + 1)) F), u ∈ J0 F (blkOf B) →
      Matrix.GeneralLinearGroup.toLin g =
        LinearMap.GeneralLinearGroup.ofLinearEquiv (g'.restrictScalars F) *
          Matrix.GeneralLinearGroup.toLin u →
      ((iwahoriRotation hπ m ^ (ν * s))⁻¹ * (g⁻¹ * Matrix.GeneralLinearGroup.toLin.symm
          (subfieldUnits F E (Fin (m + 1) → F) δ * Matrix.GeneralLinearGroup.toLin γ') * g) ∈
        J0 F (blkOf B) ↔
      (Matrix.GeneralLinearGroup.toLin.symm
          (LinearMap.GeneralLinearGroup.ofLinearEquiv (g'.restrictScalars F)))⁻¹ * γ' *
        Matrix.GeneralLinearGroup.toLin.symm
          (LinearMap.GeneralLinearGroup.ofLinearEquiv (g'.restrictScalars F)) ∈ J0 F (blkOf B)))

theorem parahoricRotationCoset : ParahoricRotationCosetStatement.{u, v} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ _ _ _ π hπ m B s t hs hper ν x
    exact mem_coset_iff_shifts hπ B hs hper ν x
  · intro F _ _ _ _ π hπ m B s t hs hper ν u hu x
    exact conj_mem_coset_iff hπ B hs hper ν hu x
  · intro F _ _ _ _ π hπ m E _ _ _ _ _ s' α hN hDE ϖE hϖE b ν δ hδ
    exact shifts_subfieldUnits_repeatShape hπ α hN hDE hϖE b ν δ hδ
  · intro F _ _ _ _ π hπ m B s t hs hper E _ _ _ _ ν δ hδ γ' g' u g hu hg
    exact conj_mem_coset_iff_of_linearEquiv hπ B hs hper ν δ hδ γ' g' hu hg

end Langlands.BaseChange
