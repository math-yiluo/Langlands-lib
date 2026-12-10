import Langlands.BaseChange.CyclicIwahoriSimpleCosets
import Langlands.Representation.Jacquet.StablePairingProof

/-! # Injectivity of a simple Iwahori compression -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet CyclicIwahoriSimpleCosets GeneralLinear ValuativeRel

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)

local notation "G" => GeneralLinear (m + 1) F
local notation "I" => rotationParahoric hϖ (BlockShape.singletons (m + 1))

private theorem simple_involutive {L : Type u} [Field L] {i j : Fin (m + 1)} :
    (permutation (m + 1) L (Equiv.swap i j))⁻¹ = permutation (m + 1) L (Equiv.swap i j) := by
  rw [permutation_inv, Equiv.swap_inv]

private theorem swap_transvection_swap {L : Type u} [Field L] {i j : Fin (m + 1)}
    (hij : i ≠ j) (a : L) :
    permutation (m + 1) L (Equiv.swap i j) * transvectionUnit i j hij a *
        permutation (m + 1) L (Equiv.swap i j) = transvectionUnit j i hij.symm a := by
  nth_rw 2 [← simple_involutive (i := i) (j := j) (L := L)]
  apply Matrix.GeneralLinearGroup.ext
  intro r t
  rw [permutation_conjugate_entry, Equiv.swap_inv]
  change Matrix.transvection i j a _ _ = Matrix.transvection j i a r t
  have hr : i = Equiv.swap i j r ↔ j = r := by
    rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, eq_comm]
  have ht : j = Equiv.swap i j t ↔ i = t := by
    rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, eq_comm]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    Equiv.apply_eq_iff_eq, hr, ht]

private theorem lower_upper_swap_mem_upper {L : Type u} [Field L] {i j : Fin (m + 1)}
    (hlt : i < j) {a : L} (ha : a ≠ 0) :
    transvectionUnit j i hlt.ne.symm a * transvectionUnit i j hlt.ne (-a⁻¹) *
        permutation (m + 1) L (Equiv.swap i j) ∈ upperTriangularSubgroup (m + 1) L := by
  rw [mem_upperTriangularSubgroup_iff]
  intro r t htr
  rw [mul_permutation_entry]
  change (Matrix.transvection j i a * Matrix.transvection i j (-a⁻¹)) r
    (Equiv.swap i j t) = 0
  by_cases ht : t = i
  · subst t
    rw [Equiv.swap_apply_left, Matrix.mul_transvection_apply_same]
    have hri : r ≠ i := ne_of_gt htr
    by_cases hr : r = j
    · subst r
      simp [Matrix.transvection, hlt.ne, hlt.ne.symm, ha]
    · simp [Matrix.transvection, hr, Ne.symm hr, hri]
  · have hs : Equiv.swap i j t ≠ j := by simpa [Equiv.swap_apply_eq_iff] using ht
    rw [Matrix.mul_transvection_apply_of_ne (hb := hs)]
    by_cases ht' : t = j
    · subst t
      have hri : r ≠ i := ne_of_gt (hlt.trans htr)
      simp [Matrix.transvection, Ne.symm (ne_of_gt htr), hri]
    · rw [Equiv.swap_apply_of_ne_of_ne ht ht']
      simp [Matrix.transvection, ne_of_gt htr, Ne.symm ht]

private theorem simple_conjugate_factor {i j : Fin (m + 1)} (hlt : i < j)
    {a : 𝓀[F]} (ha : a ≠ 0) :
    let s := permutation (m + 1) F (Equiv.swap i j)
    ∃ k₁ ∈ I, ∃ k₂ ∈ I, s * (simpleCosetRep hϖ hlt a : G) * s = k₁ * s * k₂ := by
  intro s
  let p : Kint F m := ⟨s, AffineGeneric.permutation_mem_integralSubgroup _⟩
  let u := simpleCosetRep hϖ hlt a
  let w := simpleCosetRep hϖ hlt (-a⁻¹)
  let k := p * toIntegral hϖ u * p * toIntegral hϖ w * p
  have hp : red F m p = permutation (m + 1) 𝓀[F] (Equiv.swap i j) :=
    AffineGeneric.reduction_permutation _
  have hk : k.val ∈ I := by
    change k.val ∈ J0 F (blkOf (BlockShape.singletons (m + 1)))
    apply (red_mem_parabolic_iff k).mp
    apply (BlockShape.singletons_mem_parabolic_iff _ _).mpr
    change red F m k ∈ upperTriangularSubgroup (m + 1) 𝓀[F]
    simpa only [k, map_mul, hp, u, w, red_simpleCosetRep, swap_transvection_swap] using
      lower_upper_swap_mem_upper hlt ha
  refine ⟨k.val, hk, w.val⁻¹, (I).inv_mem w.property, ?_⟩
  have hss : s * s = 1 :=
    (congrArg (s * ·) (simple_involutive (L := F) (i := i) (j := j)).symm).trans
      (mul_inv_cancel s)
  change s * u.val * s = (s * u.val * s * w.val * s) * s * w.val⁻¹
  calc
    _ = (s * u.val * s) * (w.val * (s * s) * w.val⁻¹) := by rw [hss, mul_one, mul_inv_cancel, mul_one]
    _ = _ := by group

variable {V : Type v} [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 650000 in
/-- The compressed action of a finite simple reflection on standard Iwahori fixed vectors
is injective for any smooth complex representation. -/
def StandardIwahoriSimpleCompressionStatement
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ) : Prop :=
  ∀ (i j : Fin (m + 1)), j.val = i.val + 1 →
    let C : Module.End ℂ (fixedVectors ρ (I).toSubgroup) :=
      Jacquet.compressedAction ρ hρ I (SubfieldOrbitalDescent.isCompact_J0 hϖ _)
        (permutation (m + 1) F (Equiv.swap i j))
    LinearMap.ker C = ⊥

set_option maxHeartbeats 650000 in
theorem standardIwahoriSimpleCompression (ρ : Representation ℂ G V) (hρ : IsSmooth ρ) :
    StandardIwahoriSimpleCompressionStatement (m := m) (V := V) hϖ ρ hρ := by
  intro i j hij
  have hlt : i < j := by omega
  let s := permutation (m + 1) F (Equiv.swap i j)
  let hI : IsCompact (I : Set G) := SubfieldOrbitalDescent.isCompact_J0 hϖ _
  let A := Compact.averageMap ρ hρ I hI
  let C := Jacquet.compressedAction ρ hρ I hI s
  change LinearMap.ker C = ⊥
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hxzero : C x = 0 := LinearMap.mem_ker.mp hx
  let S := conjIntersectionSubgroup I s
  let : Fintype 𝓀[F] := Fintype.ofFinite _
  let e : 𝓀[F] ≃ I ⧸ S := simpleCosetEquiv hϖ hij
  let : Fintype (I ⧸ S) := Fintype.ofEquiv 𝓀[F] e
  let u : 𝓀[F] → I := simpleCosetRep hϖ hlt
  have havg : (C x : V) =
      (Fintype.card (I ⧸ S) : ℂ)⁻¹ • ∑ a : 𝓀[F], ρ ((u a : G) * s) x.val := by
    change A (ρ s x.val) = _
    rw [averageMap_rho_eq_sum ρ hρ I hI s x.property]
    congr 1
    refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
    have he : e a = QuotientGroup.mk (u a) := simpleCosetEquiv_apply hϖ hij a
    rw [he]
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul S (u a)
    have hki : s⁻¹ * (k.val : G) * s ∈ I := k.property
    have heq : (((QuotientGroup.mk (u a) : I ⧸ S).out : I) : G) * s =
        (u a : G) * s * (s⁻¹ * (k.val : G) * s) := by
      rw [hk]
      change (u a : G) * (k.val : G) * s = _
      group
    have hfix : ρ (s⁻¹ * (k.val : G) * s) x.val = x.val := x.property ⟨_, hki⟩
    rw [heq, map_mul ρ ((u a : G) * s) (s⁻¹ * (k.val : G) * s),
      Module.End.mul_apply, hfix]
  have hsum : ∑ a : 𝓀[F], ρ ((u a : G) * s) x.val = 0 := by
    have hcard : (Fintype.card (I ⧸ S) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hxzero, ZeroMemClass.coe_zero] at havg
    exact (smul_eq_zero.mp havg.symm).resolve_left (inv_ne_zero hcard)
  let D : V →ₗ[ℂ] V := A.comp (ρ s)
  have hterm (a : 𝓀[F]) (ha : a ≠ 0) : D (ρ ((u a : G) * s) x.val) = 0 := by
    obtain ⟨k₁, hk₁, k₂, hk₂, he⟩ := simple_conjugate_factor hϖ hlt ha
    change s * (u a : G) * s = k₁ * s * k₂ at he
    have hρmul : ρ (s * ((u a : G) * s)) x.val = ρ s (ρ ((u a : G) * s) x.val) := by
      rw [map_mul, Module.End.mul_apply]
    change A (ρ s (ρ ((u a : G) * s) x.val)) = 0
    rw [← hρmul, ← mul_assoc, he]
    have hfix : ρ k₂ x.val = x.val := x.property ⟨k₂, hk₂⟩
    simp only [map_mul, Module.End.mul_apply, hfix]
    exact (Jacquet.averageMap_apply_of_mem ρ hρ I hI hk₁ _).trans
      (congrArg Subtype.val hxzero)
  have hu0 : (u 0 : G) = 1 := by
    apply Units.ext
    change Matrix.transvection i j ((IntegralReduction.residueSection 𝒪[F] 0 : 𝒪[F]) : F) = 1
    rw [IntegralReduction.residueSection_zero]
    simp
  have hz : D (ρ ((u 0 : G) * s) x.val) = x.val := by
    change A (ρ s (ρ ((u 0 : G) * s) x.val)) = x.val
    have hρmul : ρ (s * s) x.val = ρ s (ρ s x.val) := by
      rw [map_mul, Module.End.mul_apply]
    have hss : s * s = 1 := by
      calc
        s * s = s * s⁻¹ := congrArg (s * ·) (simple_involutive (L := F) (i := i) (j := j)).symm
        _ = 1 := mul_inv_cancel s
    rw [hu0, one_mul, ← hρmul, hss, map_one, Module.End.one_apply]
    exact Compact.averageMap_id ρ hρ I hI x.val x.property
  have hD := congrArg D hsum
  rw [map_sum, map_zero, Finset.sum_eq_single 0 (fun a _ => hterm a) (by simp)] at hD
  exact Subtype.ext (hz.symm.trans hD)

end Langlands.BaseChange
