import Mathlib.Algebra.Module.Lattice
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-! # Reduction and intersection of prime Tate lattices -/

noncomputable section

open scoped Pointwise nonZeroDivisors

namespace Langlands.AbelianVariety

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The image of reduction of a finite free module at level `ℓ ^ n` has
order `(ℓ ^ n) ^ r`, where `r` is the rank of the module. -/
theorem natCard_range_of_ker_eq_pow_smul_top {M N : Type*}
    [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M]
    [AddCommGroup N] [Module ℤ_[ℓ] N] (f : M →ₗ[ℤ_[ℓ]] N) (n : ℕ)
    (hf : LinearMap.ker f = (ℓ : ℤ_[ℓ]) ^ n • ⊤) :
    Nat.card (LinearMap.range f) = (ℓ ^ n) ^ Module.finrank ℤ_[ℓ] M := by
  classical
  let b := (Module.finBasis ℤ_[ℓ] M).equivFun
  let z : ℤ_[ℓ] →+* ZMod (ℓ ^ n) := PadicInt.toZModPow n
  let r : M →+ (Fin (Module.finrank ℤ_[ℓ] M) → ZMod (ℓ ^ n)) :=
    (AddMonoidHom.pi fun i => z.toAddMonoidHom.comp
      (LinearMap.proj (R := ℤ_[ℓ]) i).toAddMonoidHom).comp b.toAddEquiv.toAddMonoidHom
  have hr (x : M) (i : Fin (Module.finrank ℤ_[ℓ] M)) : r x i = z (b x i) := rfl
  have hs : Function.Surjective r := by
    intro x
    choose y hy using fun i => ZMod.ringHom_surjective z (x i)
    refine ⟨b.symm y, funext fun i => ?_⟩
    rw [hr, b.apply_symm_apply, hy]
  have hker : f.toAddMonoidHom.ker = r.ker := by
    ext x
    change (x ∈ LinearMap.ker f) ↔ r x = 0
    rw [hf, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, funext_iff, Pi.zero_apply, hr]
    have hzero (a : ℤ_[ℓ]) : z a = 0 ↔ (ℓ : ℤ_[ℓ]) ^ n ∣ a := by
      rw [← RingHom.mem_ker, show RingHom.ker z = _ from PadicInt.ker_toZModPow n,
        Ideal.mem_span_singleton]
    simp_rw [hzero]
    constructor
    · rintro ⟨y, rfl⟩ i
      exact ⟨b y i, by rw [map_smul, Pi.smul_apply, smul_eq_mul]⟩
    · intro hx
      choose y hy using hx
      refine ⟨b.symm y, b.injective ?_⟩
      ext i
      rw [map_smul, Pi.smul_apply, b.apply_symm_apply, smul_eq_mul, ← hy]
  let e := (QuotientAddGroup.quotientKerEquivRange f.toAddMonoidHom).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective r hs))
  let : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero⟩
  exact (Nat.card_congr e.toEquiv).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_fin])

variable {M V : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]
    [Module.Finite ℤ_[ℓ] M] [AddCommGroup V] [Module ℚ_[ℓ] V]
    [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]

/-- The integral submodule cut out by a rational subspace. -/
abbrev integralIntersection (i : M →ₗ[ℤ_[ℓ]] V) (U : Submodule ℚ_[ℓ] V) :
    Submodule ℤ_[ℓ] M :=
  (U.restrictScalars ℤ_[ℓ]).comap i

omit [Module.Finite ℤ_[ℓ] M] in
/-- The integral intersection spans the rational subspace after localization. -/
theorem span_integralIntersection (i : M →ₗ[ℤ_[ℓ]] V) [IsLocalizedModule ℤ_[ℓ]⁰ i]
    (U : Submodule ℚ_[ℓ] V) :
    Submodule.span ℚ_[ℓ] (↑((integralIntersection i U).map i) : Set V) = U := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · intro y hy
    obtain ⟨⟨x, d⟩, hd⟩ := IsLocalizedModule.surj ℤ_[ℓ]⁰ i y
    have he : (d.val : ℚ_[ℓ]) • y = i x := (algebraMap_smul ℚ_[ℓ] d.val y).trans hd
    have hx : i x ∈ U := he ▸ U.smul_mem (d.val : ℚ_[ℓ]) hy
    have hd0 : (d.val : ℚ_[ℓ]) ≠ 0 :=
      PadicInt.coe_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
    have hmem := Submodule.subset_span (R := ℚ_[ℓ])
      (s := (↑((integralIntersection i U).map i) : Set V)) (show i x ∈ _ from ⟨x, hx, rfl⟩)
    rw [← he] at hmem
    simpa only [smul_smul, inv_mul_cancel₀ hd0, one_smul] using
      (Submodule.span ℚ_[ℓ] (↑((integralIntersection i U).map i) : Set V)).smul_mem
        (d.val : ℚ_[ℓ])⁻¹ hmem

/-- The integral intersection has the rank of the rational subspace. -/
theorem finrank_integralIntersection (i : M →ₗ[ℤ_[ℓ]] V) [IsLocalizedModule ℤ_[ℓ]⁰ i]
    (hi : Function.Injective i) (U : Submodule ℚ_[ℓ] V) :
    Module.finrank ℤ_[ℓ] (integralIntersection i U) = Module.finrank ℚ_[ℓ] U := by
  let L := integralIntersection i U
  let j : L →ₗ[ℤ_[ℓ]] U := (i.comp L.subtype).codRestrict (U.restrictScalars ℤ_[ℓ]) (·.property)
  let E := LinearMap.range j
  let : Submodule.IsLattice ℚ_[ℓ] E := ⟨Submodule.fg_range j, by
    apply Submodule.map_injective_of_injective U.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    convert span_integralIntersection i U using 2
    ext x
    change (∃ z, z ∈ E ∧ (z : V) = x) ↔ ∃ z ∈ L, i z = x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨j ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩⟩
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  exact ((LinearEquiv.ofInjective j hj).finrank_eq).trans
    (congrArg Cardinal.toNat (Submodule.IsLattice.rank' ℚ_[ℓ] E))

/-- The reduction of the integral intersection modulo `ℓ ^ n` has
order `(ℓ ^ n) ^ dim U`. -/
theorem natCard_map_integralIntersection [Module.IsTorsionFree ℤ_[ℓ] M]
    (i : M →ₗ[ℤ_[ℓ]] V) [IsLocalizedModule ℤ_[ℓ]⁰ i] (hi : Function.Injective i)
    (U : Submodule ℚ_[ℓ] V) {N : Type*} [AddCommGroup N] [Module ℤ_[ℓ] N]
    (f : M →ₗ[ℤ_[ℓ]] N) (n : ℕ) (hf : LinearMap.ker f = (ℓ : ℤ_[ℓ]) ^ n • ⊤) :
    Nat.card ((integralIntersection i U).map f) = (ℓ ^ n) ^ Module.finrank ℚ_[ℓ] U := by
  let L := integralIntersection i U
  let g := f.comp L.subtype
  have hg : LinearMap.ker g = (ℓ : ℤ_[ℓ]) ^ n • ⊤ := by
    ext x
    change (x.val ∈ LinearMap.ker f) ↔ _
    rw [hf, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and]
    constructor
    · rintro ⟨y, hy⟩
      have hℓ : (ℓ : ℚ_[ℓ]) ^ n ≠ 0 :=
        pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
      have hUy : i y ∈ U := by
        apply (U.smul_mem_iff hℓ).mp
        have hxy := congrArg i hy
        rw [map_smul, ← algebraMap_smul ℚ_[ℓ], map_pow, map_natCast] at hxy
        exact hxy ▸ x.property
      exact ⟨⟨y, hUy⟩, Subtype.ext hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, rfl⟩
  have hr : LinearMap.range g = L.map f := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← hr, natCard_range_of_ker_eq_pow_smul_top g n hg, finrank_integralIntersection i hi U]

private theorem eq_zero_of_mem_all_pow_smul {T : Type*} [AddCommGroup T] [Module ℤ_[ℓ] T]
    [Module.Free ℤ_[ℓ] T] (x : T) (hx : ∀ n : ℕ, x ∈ (ℓ : ℤ_[ℓ]) ^ n • (⊤ : Submodule ℤ_[ℓ] T)) :
    x = 0 := by
  let b := Module.Free.chooseBasis ℤ_[ℓ] T
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [map_zero, Finsupp.zero_apply, map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hx n)
  exact ⟨b.repr y i, by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]⟩

/-- Enlarging the integral intersection by progressively deeper powers
of `ℓ` gives a family whose intersection is the original submodule. -/
theorem iInf_integralIntersection_sup_pow_smul (i : M →ₗ[ℤ_[ℓ]] V)
    (U : Submodule ℚ_[ℓ] V) :
    (⨅ n : ℕ, integralIntersection i U ⊔ (ℓ : ℤ_[ℓ]) ^ n • ⊤) = integralIntersection i U := by
  let q := (U.mkQ.restrictScalars ℤ_[ℓ]).comp i
  let E := LinearMap.range q
  let f := q.rangeRestrict
  have : Module.IsTorsionFree ℤ_[ℓ] (V ⧸ U) :=
    Module.IsTorsionFree.trans_faithfulSMul ℤ_[ℓ] ℚ_[ℓ] _
  let : Module.Finite ℤ_[ℓ] E := Module.Finite.range q
  let : Module.Free ℤ_[ℓ] E := inferInstance
  have hq : LinearMap.ker f = integralIntersection i U := by
    ext x
    change f x = 0 ↔ i x ∈ U
    rw [← Submodule.coe_eq_zero]
    exact Submodule.Quotient.mk_eq_zero U
  refine le_antisymm ?_ (le_iInf fun _ => le_sup_left)
  intro x hx
  rw [← hq]
  have hfx : f x = 0 := by
    apply eq_zero_of_mem_all_pow_smul (ℓ := ℓ)
    intro n
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp hx n)
    obtain ⟨c, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hb
    have hfa : f a = 0 := LinearMap.mem_ker.mp (hq.symm ▸ ha)
    rw [map_add, hfa, zero_add, map_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  exact hq ▸ LinearMap.mem_ker.mpr hfx

end Langlands.AbelianVariety

#print axioms Langlands.AbelianVariety.natCard_range_of_ker_eq_pow_smul_top
#print axioms Langlands.AbelianVariety.integralIntersection
#print axioms Langlands.AbelianVariety.span_integralIntersection
#print axioms Langlands.AbelianVariety.finrank_integralIntersection
#print axioms Langlands.AbelianVariety.natCard_map_integralIntersection
#print axioms Langlands.AbelianVariety.eq_zero_of_mem_all_pow_smul
#print axioms Langlands.AbelianVariety.iInf_integralIntersection_sup_pow_smul
