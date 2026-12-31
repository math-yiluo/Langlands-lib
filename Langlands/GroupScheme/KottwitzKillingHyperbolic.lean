import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Lie.CartanCriterion

/-! # Hyperbolic summands from an integral adjoint grading -/

noncomputable section
universe u
namespace Langlands.GroupScheme.KottwitzHilbert
open Module

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]

private def pairing (B : LinearMap.BilinForm K V) (P N : Submodule K V) :
    P →ₗ[K] Dual K N := N.subtype.dualMap.comp (LinearMap.comp B P.subtype)

private theorem pairing_injective {B : LinearMap.BilinForm K V} {Z P N : Submodule K V}
    (ht : Z ⊔ (P ⊔ N) = ⊤) (hk : LinearMap.ker B ≤ Z) (hd : Disjoint P Z)
    (hpz : ∀ x ∈ P, ∀ y ∈ Z, B x y = 0) (hpp : ∀ x ∈ P, ∀ y ∈ P, B x y = 0) :
    Function.Injective (pairing B P N) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  apply (Submodule.disjoint_def.mp hd _ x.property)
  apply hk
  rw [LinearMap.mem_ker]
  ext y
  have hy : y ∈ Z ⊔ (P ⊔ N) := ht.symm ▸ Submodule.mem_top
  obtain ⟨z, hz, u, hu, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨p, hp, n, hn, rfl⟩ := Submodule.mem_sup.mp hu
  rw [map_add, map_add, hpz x x.property z hz, hpp x x.property p hp, zero_add, zero_add]
  exact LinearMap.congr_fun hx ⟨n, hn⟩

variable [FiniteDimensional K V]

private theorem hyperbolic_pair {B : LinearMap.BilinForm K V} (hs : B.IsSymm)
    {Z P N : Submodule K V} (ht : Z ⊔ (P ⊔ N) = ⊤) (hk : LinearMap.ker B ≤ Z)
    (hdp : Disjoint P Z) (hdn : Disjoint N Z)
    (hpz : ∀ x ∈ P, ∀ y ∈ Z, B x y = 0) (hpp : ∀ x ∈ P, ∀ y ∈ P, B x y = 0)
    (hnz : ∀ x ∈ N, ∀ y ∈ Z, B x y = 0) (hnn : ∀ x ∈ N, ∀ y ∈ N, B x y = 0) :
    ∃ e : (Z × (P × Dual K P)) ≃ₗ[K] V, ∀ z,
      B (e z) (e z) = B z.1.val z.1.val + 2 * z.2.2 z.2.1 := by
  have hi := pairing_injective ht hk hdp hpz hpp
  have hj := pairing_injective (N := P) (P := N) (by rwa [sup_comm N P]) hk hdn hnz hnn
  have dim : finrank K N = finrank K (Dual K P) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hj) ?_
    simpa using LinearMap.finrank_le_finrank_of_injective hi
  let d := LinearEquiv.ofInjectiveOfFinrankEq (pairing B N P) hj dim
  let t := Z.subtype.coprod (P.subtype.coprod N.subtype)
  have hb : Function.Bijective t := by
    constructor
    · refine (injective_iff_map_eq_zero t).mpr ?_
      rintro ⟨z, p, n⟩ h
      change z.val + (p.val + n.val) = 0 at h
      have he : n = 0 := by
        apply hj
        rw [map_zero]
        ext y
        have hy := congrArg (B y.val) h
        rw [map_add, map_add, hpz _ y.property _ z.property, hpp _ y.property _ p.property,
          zero_add, zero_add, map_zero, hs.eq] at hy
        exact hy
      subst n
      have h' : p.val = -z.val := by simpa [add_comm, eq_neg_iff_add_eq_zero] using h
      have ep : p = 0 := Subtype.ext (Submodule.disjoint_def.mp hdp _ p.property
        (h'.symm ▸ Z.neg_mem z.property))
      subst p
      have ez : z = 0 := Subtype.ext (by simpa using h)
      subst z
      rfl
    · intro x
      have hx : x ∈ Z ⊔ (P ⊔ N) := ht.symm ▸ Submodule.mem_top
      obtain ⟨z, hz, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨p, hp, n, hn, rfl⟩ := Submodule.mem_sup.mp hu
      exact ⟨(⟨z, hz⟩, ⟨p, hp⟩, ⟨n, hn⟩), rfl⟩
  let a := (LinearEquiv.refl K Z).prodCongr ((LinearEquiv.refl K P).prodCongr d.symm)
  refine ⟨a.trans (LinearEquiv.ofBijective t hb), ?_⟩
  rintro ⟨z, p, l⟩
  obtain ⟨n, rfl⟩ := d.surjective l
  change B (z.val + (p.val + (d.symm (d n)).val)) (z.val + (p.val + (d.symm (d n)).val)) =
    B z.val z.val + 2 * B n.val p.val
  rw [d.symm_apply_apply]
  simp only [map_add, LinearMap.add_apply, hs.eq z.val p.val, hs.eq z.val n.val,
    hs.eq p.val n.val, hpz _ p.property _ z.property, hnz _ n.property _ z.property,
    hpp _ p.property _ p.property, hnn _ n.property _ n.property]
  ring

open LieAlgebra

variable [CharZero K] {L : Type u} [LieRing L] [LieAlgebra K L]
    {x : L} {W : ℤ → Submodule K L}

private theorem orthogonal_weights
    (hw : ∀ n y, y ∈ W n ↔ ⁅x, y⁆ = (n : K) • y)
    {m n : ℤ} (hmn : m + n ≠ 0) {y z : L} (hy : y ∈ W m) (hz : z ∈ W n) :
    killingForm K L y z = 0 := by
  have h := LieModule.traceForm_apply_lie_apply' K L L x y z
  rw [(hw m y).mp hy, (hw n z).mp hz, map_smul, LinearMap.smul_apply, map_smul,
    smul_eq_mul, smul_eq_mul] at h
  apply (mul_eq_zero.mp (show ((m + n : ℤ) : K) * killingForm K L y z = 0 by
    rw [Int.cast_add, add_mul]
    exact eq_neg_iff_add_eq_zero.mp h)).resolve_left
  exact_mod_cast hmn

private theorem one_side (hw : ∀ n y, y ∈ W n ↔ ⁅x, y⁆ = (n : K) • y)
    (s : ℤ → Prop) (h0 : ∀ m, s m → m ≠ 0) (hadd : ∀ m n, s m → s n → m + n ≠ 0) :
    let P := ⨆ (m) (_ : s m), W m
    Disjoint P (W 0) ∧
    (∀ y ∈ P, ∀ z ∈ W 0, killingForm K L y z = 0) ∧
    (∀ y ∈ P, ∀ z ∈ P, killingForm K L y z = 0) := by
  intro P
  have hi : iSupIndep W := by
    apply ((Module.End.eigenspaces_iSupIndep (ad K L x)).comp
      (Int.cast_injective (α := K))).mono
    intro n y hy
    exact Module.End.mem_eigenspace_iff.mpr ((hw n y).mp hy)
  have aux (n : ℤ) (hn : ∀ m, s m → m + n ≠ 0) (z : L) (hz : z ∈ W n) :
      P ≤ LinearMap.ker ((killingForm K L).flip z) := by
    exact iSup₂_le fun m hm y hy => orthogonal_weights hw (hn m hm) hy hz
  refine ⟨(hi 0).symm.mono_left (iSup₂_le fun m hm =>
    le_iSup₂_of_le m (h0 m hm) le_rfl), ?_, ?_⟩
  · exact fun y hy z hz => aux 0 (by simpa using h0) z hz hy
  · intro y hy
    have h : P ≤ LinearMap.ker (killingForm K L y) :=
      iSup₂_le fun n hn z hz => aux n (fun m hm => hadd m n hm hn) z hz hy
    exact fun z hz => h hz

/-- An integral adjoint grading splits the Killing self-pairing as its
zero-weight restriction and a hyperbolic form. -/
theorem killing_hyperbolic [FiniteDimensional K L] [HasCentralRadical K L]
    (ht : ⨆ n, W n = ⊤) (hw : ∀ n y, y ∈ W n ↔ ⁅x, y⁆ = (n : K) • y) :
    ∃ (P : Submodule K L) (e : (W 0 × (P × Dual K P)) ≃ₗ[K] L), ∀ z,
      killingForm K L (e z) (e z) = killingForm K L z.1.val z.1.val + 2 * z.2.2 z.2.1 := by
  let P := ⨆ (m : ℤ) (_ : 0 < m), W m
  let N := ⨆ (m : ℤ) (_ : m < 0), W m
  have htop : W 0 ⊔ (P ⊔ N) = ⊤ := by
    apply top_unique
    rw [← ht]
    refine iSup_le fun n => ?_
    rcases lt_trichotomy 0 n with hn | rfl | hn
    · exact le_sup_of_le_right (le_sup_of_le_left (le_iSup₂_of_le n hn le_rfl))
    · exact le_sup_left
    · exact le_sup_of_le_right (le_sup_of_le_right (le_iSup₂_of_le n hn le_rfl))
  have hk : LinearMap.ker (killingForm K L) ≤ W 0 := by
    intro y hy
    rw [hw, Int.cast_zero, zero_smul]
    rw [← LieIdeal.coe_killingCompl_top] at hy
    have hc := killingCompl_top_le_radical K L hy
    rw [radical_eq_center] at hc
    exact (LieModule.mem_maxTrivSubmodule K L L y).mp hc x
  obtain ⟨hdp, hpz, hpp⟩ := one_side hw (0 < ·) (by intros; omega) (by intros; omega)
  obtain ⟨hdn, hnz, hnn⟩ := one_side hw (· < 0) (by intros; omega) (by intros; omega)
  exact ⟨P, hyperbolic_pair (B := killingForm K L) ⟨LieModule.traceForm_comm K L L⟩ htop hk hdp hdn hpz hpp hnz hnn⟩

end Langlands.GroupScheme.KottwitzHilbert
