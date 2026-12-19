import Langlands.Endoscopy.Weighted.DiagramCenters
import Langlands.Endoscopy.Weighted.CentralProjection.IsogenyDenominatorProof

/-! # Proof of the central splitting of the twisted diagram -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection
open scoped TensorProduct

universe u

namespace DiagramCentersProof

/-! ### Base change along a field of characteristic zero -/

section BaseChange

variable (k : Type u) [Field k]

theorem int_flat [CharZero k] : Module.Flat ℤ k := by
  infer_instance

theorem baseChange_injective [CharZero k] {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (hf : Function.Injective f) : Function.Injective (f.baseChange k) := by
  have := int_flat k
  rw [LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap f hf

theorem tmul_eq_smul {M : Type*} [AddCommGroup M] (a : k) (m : M) :
    a ⊗ₜ[ℤ] m = a • ((1 : k) ⊗ₜ[ℤ] m) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem one_tmul_nsmul {M : Type*} [AddCommGroup M] (n : ℕ) (m : M) :
    (1 : k) ⊗ₜ[ℤ] (n • m) = (n : k) • ((1 : k) ⊗ₜ[ℤ] m) := by
  rw [TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]

/-- A `k`-submodule of `k ⊗ M` containing every `1 ⊗ m` is everything. -/
theorem mem_of_one_tmul {M : Type*} [AddCommGroup M] (S : Submodule k (k ⊗[ℤ] M))
    (h : ∀ m, (1 : k) ⊗ₜ[ℤ] m ∈ S) (v : k ⊗[ℤ] M) : v ∈ S := by
  induction v using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | tmul a m =>
    rw [tmul_eq_smul k a m]
    exact S.smul_mem a (h m)
  | add x y hx hy => exact S.add_mem hx hy

/-- `k`-linear maps out of `k ⊗ M` agree once they agree on every `1 ⊗ m`. -/
theorem tensor_ext {M V : Type*} [AddCommGroup M] [AddCommGroup V] [Module k V]
    {F G : k ⊗[ℤ] M →ₗ[k] V} (h : ∀ m, F ((1 : k) ⊗ₜ[ℤ] m) = G ((1 : k) ⊗ₜ[ℤ] m)) :
    F = G := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a m
  rw [tmul_eq_smul k a m, map_smul, map_smul, h]

end BaseChange

/-! ### The Weyl norm on cocharacters -/

section Weyl

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

theorem weyl_sub_mem (w : P.weylGroup) (x : X) : w • x - x ∈ P.rootSpan ℤ := by
  obtain ⟨g, hg⟩ := w
  change g • x - x ∈ P.rootSpan ℤ
  induction hg using RootPairing.weylGroup.induction generalizing x with
  | mem i =>
    change P.reflection i x - x ∈ P.rootSpan ℤ
    rw [P.reflection_apply, sub_right_comm, sub_self, zero_sub]
    exact (P.rootSpan ℤ).neg_mem ((P.rootSpan ℤ).smul_mem _ (P.rootSpanMem ℤ i).property)
  | one => simp
  | mul g h _ _ ihg ihh =>
    rw [mul_smul, ← sub_add_sub_cancel (g • h • x) (h • x) x]
    exact (P.rootSpan ℤ).add_mem (ihg _) (ihh _)

theorem weyl_fixed_iff [Module.Free ℤ X] (x : X) :
    x ∈ P.weylGroupRootRep.invariants ↔ ∀ i, P.coroot' i x = 0 := by
  constructor
  · intro hx i
    have hi : P.reflection i x = x := hx (RootPairing.weylGroup.ofIdx P i)
    rw [P.reflection_apply, sub_eq_self] at hi
    exact (smul_eq_zero.mp hi).resolve_right (P.ne_zero i)
  · intro hx w
    obtain ⟨g, hg⟩ := w
    change g • x = x
    induction hg using RootPairing.weylGroup.induction with
    | mem i =>
      change P.reflection i x = x
      rw [P.reflection_apply, hx, zero_smul, sub_zero]
    | one => exact one_smul _ _
    | mul g h _ _ ihg ihh => rw [mul_smul, ihh, ihg]

theorem norm_kills_span [Finite ι] [Module.Free ℤ X] [Fintype P.weylGroup]
    (x : X) (hx : x ∈ P.rootSpan ℤ) : P.weylGroupRootRep.norm x = 0 := by
  let := Fintype.ofFinite ι
  have hfix : P.weylGroupRootRep.norm x ∈ P.weylGroupRootRep.invariants :=
    fun g => P.weylGroupRootRep.self_norm_apply g x
  have hv := (weyl_fixed_iff P _).mp hfix
  apply Submodule.disjoint_def.mp P.disjoint_rootSpan_ker_rootForm
  · rw [Representation.norm, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun w _ => ?_
    change w • x ∈ P.rootSpan ℤ
    simpa only [sub_add_cancel] using (P.rootSpan ℤ).add_mem (weyl_sub_mem P w x) hx
  · rw [LinearMap.mem_ker]
    ext y
    simp only [P.rootForm_apply_apply, hv, zero_mul, Finset.sum_const_zero, LinearMap.zero_apply]

end Weyl

section Central

variable (C : BasedDatum.{0,0,0})

theorem norm_mem_central [Fintype C.datum.flip.weylGroup] (y : C.Y) :
    C.datum.flip.weylGroupRootRep.norm y ∈ centralLattice C := by
  refine (Submodule.mem_iInf (fun j => LinearMap.ker (C.datum.root' j))).mpr
    fun j => LinearMap.mem_ker.mpr ?_
  exact (weyl_fixed_iff C.datum.flip _).mp
    (fun g => C.datum.flip.weylGroupRootRep.self_norm_apply g y) j

theorem sub_norm_mem_coroot [Fintype C.datum.flip.weylGroup] (y : C.Y) :
    Nat.card C.datum.flip.weylGroup • y - C.datum.flip.weylGroupRootRep.norm y ∈
      corootLattice C := by
  rw [Representation.norm, LinearMap.sum_apply, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun w _ => ?_
  change y - w • y ∈ C.datum.flip.rootSpan ℤ
  simpa only [neg_sub] using (C.datum.flip.rootSpan ℤ).neg_mem (weyl_sub_mem C.datum.flip w y)

theorem norm_central [Fintype C.datum.flip.weylGroup] (z : C.Y) (hz : z ∈ centralLattice C) :
    C.datum.flip.weylGroupRootRep.norm z = Nat.card C.datum.flip.weylGroup • z := by
  have hz' : z ∈ C.datum.flip.weylGroupRootRep.invariants :=
    (weyl_fixed_iff C.datum.flip z).mpr fun j => LinearMap.mem_ker.mp
      ((Submodule.mem_iInf (fun j => LinearMap.ker (C.datum.root' j))).mp hz j)
  simp only [Representation.norm, LinearMap.sum_apply,
    (C.datum.flip.weylGroupRootRep.mem_invariants z).mp hz', Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card]

end Central

end DiagramCentersProof

open DiagramCentersProof

/-- After extension to a field of characteristic zero, the cocharacter space of a based root
datum is the direct sum of the span of the coroots and of the central cocharacters. The first
summand is given by any injective map whose image is the integral coroot lattice. -/
theorem centralCoordinates_bijective (C : BasedDatum.{0,0,0}) {M : Type*} [AddCommGroup M]
    (a : M →ₗ[ℤ] C.Y) (ha : Function.Injective a) (hr : LinearMap.range a = corootLattice C)
    (k : Type u) [Field k] [CharZero k] :
    Function.Bijective ((a.baseChange k).coprod ((centralLattice C).subtype.baseChange k)) := by
  let P := C.datum.flip
  have := Langlands.Ngo.finite_weylGroup P
  let := Fintype.ofFinite P.weylGroup
  set N := P.weylGroupRootRep.norm with hN
  set n := Nat.card P.weylGroup with hn
  have hn0 : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hNa : (N.baseChange k) ∘ₗ (a.baseChange k) = 0 := by
    apply tensor_ext k
    intro m
    have h0 : N (a m) = 0 := norm_kills_span P _ (by
      show a m ∈ corootLattice C
      rw [← hr]
      exact LinearMap.mem_range_self a m)
    simp [LinearMap.baseChange_tmul, h0]
  have hNz : (N.baseChange k) ∘ₗ ((centralLattice C).subtype.baseChange k) =
      (n : k) • (centralLattice C).subtype.baseChange k := by
    apply tensor_ext k
    intro z
    have h0 : N z.1 = n • z.1 := norm_central C z.1 z.2
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, Submodule.coe_subtype, h0,
      LinearMap.smul_apply, one_tmul_nsmul]
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, z⟩ h
    rw [LinearMap.coprod_apply] at h
    have h1 := congrArg (N.baseChange k) h
    rw [map_add, map_zero, ← LinearMap.comp_apply, hNa, ← LinearMap.comp_apply, hNz,
      LinearMap.zero_apply, zero_add, LinearMap.smul_apply, smul_eq_zero] at h1
    have hz : z = 0 := baseChange_injective k _ (Submodule.injective_subtype _)
      ((h1.resolve_left hn0).trans (map_zero _).symm)
    rw [hz, map_zero, add_zero] at h
    have hx : x = 0 := baseChange_injective k a ha (h.trans (map_zero _).symm)
    rw [hx, hz, Prod.mk_zero_zero]
  · intro w
    suffices w ∈ LinearMap.range
        ((a.baseChange k).coprod ((centralLattice C).subtype.baseChange k)) from this
    apply mem_of_one_tmul k
    intro y
    have h1 : n • y - N y ∈ corootLattice C := sub_norm_mem_coroot C y
    rw [← hr] at h1
    obtain ⟨m, hm⟩ := h1
    have h2 : N y ∈ centralLattice C := norm_mem_central C y
    refine ⟨(n : k)⁻¹ • ((1 : k) ⊗ₜ[ℤ] m, (1 : k) ⊗ₜ[ℤ] (⟨N y, h2⟩ : centralLattice C)), ?_⟩
    rw [map_smul, LinearMap.coprod_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      hm, Submodule.coe_subtype, ← TensorProduct.tmul_add, sub_add_cancel, one_tmul_nsmul,
      smul_smul, inv_mul_cancel₀ hn0, one_smul]

namespace DiagramCentersProof

/-! ### The twist, its norm and the quotient map -/

section Twist

variable {D D' : BasedDatum.{0,0,0}} {θ : D.datum.Aut} {n : ℕ} {π : D.Y →+ D'.Y}

theorem twist_pow_fixed {x : D.Y} (hx : diagramTwist (D := D) θ x = x) (l : ℕ) :
    (diagramTwist (D := D) θ ^ l) x = x := by
  rw [LinearEquiv.pow_apply]
  exact Function.iterate_fixed hx l

theorem pi_twist (hq : DiagramTorusQuotient D D' θ n π) (x : D.Y) :
    π (diagramTwist (D := D) θ x) = π x := by
  have h := (hq.kernel (x - diagramTwist (D := D) θ x)).mpr ⟨1, one_pos, x, one_smul ℕ _⟩
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

theorem pi_twist_pow (hq : DiagramTorusQuotient D D' θ n π) (x : D.Y) (l : ℕ) :
    π ((diagramTwist (D := D) θ ^ l) x) = π x := by
  induction l with
  | zero => simp
  | succ l ih => rw [pow_succ', LinearEquiv.mul_apply, pi_twist hq, ih]

theorem pi_diagramNorm (hq : DiagramTorusQuotient D D' θ n π) (d : ℕ) (x : D.Y) :
    π (diagramNorm (D := D) θ d x) = d • π x := by
  simp only [diagramNorm, map_sum, pi_twist_pow hq, Finset.sum_const, Finset.card_range]

theorem norm_shift (hq : DiagramTorusQuotient D D' θ n π) (x : D.Y) :
    ∑ i ∈ Finset.range n, (diagramTwist (D := D) θ ^ (i + 1)) x =
      diagramNorm (D := D) θ n x := by
  have h1 := Finset.sum_range_succ' (fun i => (diagramTwist (D := D) θ ^ i) x) n
  have h2 := Finset.sum_range_succ (fun i => (diagramTwist (D := D) θ ^ i) x) n
  simp only [pow_zero, hq.period] at h1 h2
  exact add_right_cancel (h1.symm.trans h2)

theorem twist_diagramNorm (hq : DiagramTorusQuotient D D' θ n π) (x : D.Y) :
    diagramTwist (D := D) θ (diagramNorm (D := D) θ n x) = diagramNorm (D := D) θ n x := by
  conv_rhs => rw [← norm_shift hq x]
  unfold diagramNorm
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ', LinearEquiv.mul_apply]

theorem diagramNorm_twist (hq : DiagramTorusQuotient D D' θ n π) (x : D.Y) :
    diagramNorm (D := D) θ n (diagramTwist (D := D) θ x) = diagramNorm (D := D) θ n x := by
  conv_rhs => rw [← norm_shift hq x]
  unfold diagramNorm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ, LinearEquiv.mul_apply]

/-- The norm of the twist as an endomorphism of the cocharacters. -/
def normMap (θ : D.datum.Aut) (n : ℕ) : Module.End ℤ D.Y :=
  ∑ i ∈ Finset.range n, (diagramTwist (D := D) θ).toLinearMap ^ i

theorem normMap_apply (x : D.Y) : normMap θ n x = diagramNorm (D := D) θ n x := by
  simp only [normMap, diagramNorm, LinearMap.sum_apply, Module.End.pow_apply,
    LinearEquiv.pow_apply, LinearEquiv.coe_coe]

theorem diagramNorm_eq_zero (hq : DiagramTorusQuotient D D' θ n π) (x : D.Y) (hx : π x = 0) :
    diagramNorm (D := D) θ n x = 0 := by
  obtain ⟨m, hm, y, hy⟩ := (hq.kernel x).mp hx
  have h : m • diagramNorm (D := D) θ n x = 0 := by
    rw [← normMap_apply, ← map_nsmul, hy, map_sub, normMap_apply, normMap_apply,
      diagramNorm_twist hq, sub_self]
  have h' : (m : ℤ) • diagramNorm (D := D) θ n x = 0 := by rw [natCast_zsmul]; exact h
  exact (smul_eq_zero.mp h').resolve_left (by exact_mod_cast hm.ne')

theorem exists_normFactor (hq : DiagramTorusQuotient D D' θ n π) :
    ∃ N' : D'.Y →ₗ[ℤ] D.Y, N' ∘ₗ π.toIntLinearMap = normMap θ n := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π.toIntLinearMap LinearMap.id hq.onto
  refine ⟨normMap θ n ∘ₗ σ, LinearMap.ext fun x => ?_⟩
  have h1 : π (σ (π x)) = π x := LinearMap.congr_fun hσ (π x)
  have h2 : π (σ (π x) - x) = 0 := by rw [map_sub, h1, sub_self]
  have h3 := diagramNorm_eq_zero hq _ h2
  rw [← normMap_apply, map_sub, sub_eq_zero] at h3
  exact h3

variable (k : Type u) [Field k] [CharZero k]

omit [CharZero k] in
theorem normMap_baseChange_fixed (v : k ⊗[ℤ] D.Y)
    (hv : (diagramTwist (D := D) θ).toLinearMap.baseChange k v = v) :
    (normMap θ n).baseChange k v = (n : k) • v := by
  have h : (normMap θ n).baseChange k =
      ∑ i ∈ Finset.range n, ((diagramTwist (D := D) θ).toLinearMap.baseChange k) ^ i := by
    apply tensor_ext k
    intro x
    rw [LinearMap.baseChange_tmul, normMap, LinearMap.sum_apply, LinearMap.sum_apply,
      TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← LinearMap.baseChange_pow, LinearMap.baseChange_tmul]
  rw [h, LinearMap.sum_apply]
  simp only [Module.End.pow_apply, Function.iterate_fixed hv, Finset.sum_const, Finset.card_range,
    Nat.cast_smul_eq_nsmul]

theorem pi_injOn_fixed (hq : DiagramTorusQuotient D D' θ n π) (v : k ⊗[ℤ] D.Y)
    (hv : (diagramTwist (D := D) θ).toLinearMap.baseChange k v = v)
    (h0 : π.toIntLinearMap.baseChange k v = 0) : v = 0 := by
  obtain ⟨N', hN'⟩ := exists_normFactor hq
  have h1 : (normMap θ n).baseChange k v = 0 := by
    rw [← hN', LinearMap.baseChange_comp, LinearMap.comp_apply, h0, map_zero]
  rw [normMap_baseChange_fixed k v hv, smul_eq_zero] at h1
  exact h1.resolve_left (Nat.cast_ne_zero.mpr hq.positive.ne')

end Twist

/-! ### Roots and coroots in the diagram -/

theorem mem_centralLattice {C : BasedDatum.{0,0,0}} {z : C.Y} :
    z ∈ centralLattice C ↔ ∀ i, C.datum.root' i z = 0 := by
  simp only [centralLattice, Submodule.mem_iInf, LinearMap.mem_ker]

section Roots

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T}

theorem multiplier_pos (P : DiagramRootTable T) (i : A.I) : 0 < P.multiplier i := by
  unfold DiagramRootTable.multiplier
  refine Nat.mul_pos ?_ (P.positive i)
  cases P.row i <;> simp [DiagramRootCase.normFactor]

theorem g_fixed (C : DiagramAmbient P H G) (y : G.Y) :
    diagramTwist (D := D) T.θ (C.g y) = C.g y :=
  (C.fixed _).mp (LinearMap.mem_range_self _ _)

theorem pi_g_mem_central (C : DiagramAmbient P H G) (w : G.Y)
    (hw : ∀ i, G.datum.root' (C.barredIndex i) w = 0) : T.π (C.g w) ∈ centralLattice D' := by
  refine mem_centralLattice.mpr fun i' => ?_
  obtain ⟨i, rfl⟩ := C.firstIndex.surjective i'
  have hsum : diagramRootSum (D := D) T.θ (P.d i) (P.ambient i) (C.g w) =
      (P.d i : ℤ) * D.datum.root' (P.ambient i) (C.g w) := by
    simp only [diagramRootSum, twist_pow_fixed (g_fixed C w), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have hb := C.barred i w
  rw [hw i, nsmul_eq_mul] at hb
  rw [C.first i (C.g w), hsum, nsmul_eq_mul]
  push_cast
  calc _ = ((P.row i).normFactor * P.d i : ℤ) *
        ((P.row i).secondRootFactor * D.datum.root' (P.ambient i) (C.g w)) := by ring
    _ = 0 := by rw [← hb, mul_zero]

theorem coroot_image (T : DiagramTorusMaps D D' E A B) (P : DiagramRootTable T) (i : A.I) :
    T.π (T.f (T.e₂ (B.datum.coroot (P.matchRoot i)))) =
      P.multiplier i • T.e₁ (A.datum.coroot i) := by
  rw [P.secondCoroot i, map_nsmul, pi_diagramNorm T.quotient, P.firstCoroot i,
    DiagramRootTable.multiplier, smul_smul, smul_smul]
  congr 1
  ring

variable (k : Type u) [Field k] [CharZero k]

omit [CharZero k] in
theorem gk_fixed (C : DiagramAmbient P H G) (v : k ⊗[ℤ] G.Y) :
    (diagramTwist (D := D) T.θ).toLinearMap.baseChange k (C.g.baseChange k v) =
      C.g.baseChange k v := by
  have h : (diagramTwist (D := D) T.θ).toLinearMap ∘ₗ C.g = C.g := LinearMap.ext (g_fixed C)
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h]

theorem second_bijective (C : DiagramAmbient P H G) :
    Function.Bijective (diagramSecondCoordinates k C) := by
  have he : Function.Injective C.e := fun x y h => T.inj_f (by rw [← C.lift, ← C.lift, h])
  have hG := centralCoordinates_bijective G C.e he C.cover k
  have hH := centralCoordinates_bijective H (C.h.symm.toLinearMap.comp T.e₂.toIntLinearMap)
    (C.h.symm.injective.comp T.inj₂) C.secondCover k
  have hkk' : ∀ v, C.h.toLinearMap.baseChange k (C.h.symm.toLinearMap.baseChange k v) = v := by
    intro v
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearEquiv.comp_symm,
      LinearMap.baseChange_id, LinearMap.id_apply]
  have hk'k : ∀ v, C.h.symm.toLinearMap.baseChange k (C.h.toLinearMap.baseChange k v) = v := by
    intro v
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearEquiv.symm_comp,
      LinearMap.baseChange_id, LinearMap.id_apply]
  have hx : (C.e.comp T.e₂.toIntLinearMap).baseChange k = C.e.baseChange k ∘ₗ
      C.h.toLinearMap.baseChange k ∘ₗ
        (C.h.symm.toLinearMap.comp T.e₂.toIntLinearMap).baseChange k := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    congr 1
    ext y
    simp
  have hu : (C.e.comp (C.h.toLinearMap.comp (centralLattice H).subtype)).baseChange k =
      C.e.baseChange k ∘ₗ C.h.toLinearMap.baseChange k ∘ₗ
        (centralLattice H).subtype.baseChange k := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
  have key : ∀ x u v, diagramSecondCoordinates k C (x, (u, v)) =
      (C.e.baseChange k).coprod ((centralLattice G).subtype.baseChange k)
        (C.h.toLinearMap.baseChange k
          (((C.h.symm.toLinearMap.comp T.e₂.toIntLinearMap).baseChange k).coprod
            ((centralLattice H).subtype.baseChange k) (x, u)), v) := by
    intro x u v
    simp only [diagramSecondCoordinates, diagramCentralSum, LinearMap.coprod_apply, hx, hu,
      LinearMap.comp_apply, map_add, add_assoc]
  have hk_inj : Function.Injective (C.h.toLinearMap.baseChange k) := fun a b hab => by
    rw [← hk'k a, hab, hk'k]
  constructor
  · rintro ⟨x₁, u₁, v₁⟩ ⟨x₂, u₂, v₂⟩ h
    rw [key, key] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hG.1 h)
    obtain ⟨h3, h4⟩ := Prod.mk.inj (hH.1 (hk_inj h1))
    rw [h3, h4, h2]
  · intro w
    obtain ⟨⟨ε, v⟩, hε⟩ := hG.2 w
    obtain ⟨⟨x, u⟩, hxu⟩ := hH.2 (C.h.symm.toLinearMap.baseChange k ε)
    exact ⟨(x, (u, v)), by rw [key, hxu, hkk', hε]⟩

theorem pig_bijective (C : DiagramAmbient P H G) :
    Function.Bijective (T.π.toIntLinearMap.baseChange k ∘ₗ C.g.baseChange k) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h := pi_injOn_fixed k T.quotient (C.g.baseChange k v) (gk_fixed k C v) hv
    exact baseChange_injective k C.g C.inj_g (h.trans (map_zero _).symm)
  · intro w
    suffices w ∈ LinearMap.range (T.π.toIntLinearMap.baseChange k ∘ₗ C.g.baseChange k) from this
    apply mem_of_one_tmul k
    intro y
    obtain ⟨x, rfl⟩ := T.quotient.onto y
    obtain ⟨u, hu⟩ :=
      (C.fixed (diagramNorm (D := D) T.θ T.n x)).mpr (twist_diagramNorm T.quotient x)
    have hn0 : (T.n : k) ≠ 0 := Nat.cast_ne_zero.mpr T.quotient.positive.ne'
    refine ⟨(T.n : k)⁻¹ • ((1 : k) ⊗ₜ[ℤ] u), ?_⟩
    rw [map_smul, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hu,
      AddMonoidHom.coe_toIntLinearMap, pi_diagramNorm T.quotient, one_tmul_nsmul, smul_smul,
      inv_mul_cancel₀ hn0, one_smul]

theorem mem_span_coroots (hB : DiagramSemisimple B) (x : k ⊗[ℤ] B.Y) :
    x ∈ Submodule.span k (Set.range fun j => (1 : k) ⊗ₜ[ℤ] B.datum.coroot j) := by
  apply mem_of_one_tmul k
  intro y
  let ρ : ℚ ⊗[ℤ] B.Y →ₗ[ℚ] k ⊗[ℤ] B.Y :=
    TensorProduct.AlgebraTensorModule.map (Algebra.linearMap ℚ k) LinearMap.id
  have hρ : ∀ z : B.Y, ρ (ratMap B.Y z) = (1 : k) ⊗ₜ[ℤ] z := by
    intro z
    show TensorProduct.AlgebraTensorModule.map _ _ ((1 : ℚ) ⊗ₜ[ℤ] z) = _
    rw [TensorProduct.AlgebraTensorModule.map_tmul]
    simp
  have hle : Submodule.span ℚ (B.coroots Set.univ) ≤
      ((Submodule.span k (Set.range fun j => (1 : k) ⊗ₜ[ℤ] B.datum.coroot j)).restrictScalars
        ℚ).comap ρ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, -, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Function.comp_apply, hρ]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hy := hle (show ratMap B.Y y ∈ Submodule.span ℚ (B.coroots Set.univ) by
    rw [hB.2]; exact Submodule.mem_top)
  rw [Submodule.mem_comap, hρ] at hy
  exact hy

end Roots

/-- A linear equivalence of products that preserves both summands is a product of two
linear equivalences. -/
theorem block_diag {R V₁ V₂ W₁ W₂ : Type*} [Ring R] [AddCommGroup V₁] [AddCommGroup V₂]
    [AddCommGroup W₁] [AddCommGroup W₂] [Module R V₁] [Module R V₂] [Module R W₁] [Module R W₂]
    (L : (V₁ × V₂) ≃ₗ[R] (W₁ × W₂)) (h₁ : ∀ x, (L (x, 0)).2 = 0) (h₂ : ∀ y, (L (0, y)).1 = 0) :
    ∃ (a : V₁ ≃ₗ[R] W₁) (b : V₂ ≃ₗ[R] W₂), ∀ x y, L (x, y) = (a x, b y) := by
  let a₀ : V₁ →ₗ[R] W₁ := LinearMap.fst R W₁ W₂ ∘ₗ L.toLinearMap ∘ₗ LinearMap.inl R V₁ V₂
  let b₀ : V₂ →ₗ[R] W₂ := LinearMap.snd R W₁ W₂ ∘ₗ L.toLinearMap ∘ₗ LinearMap.inr R V₁ V₂
  have hL : ∀ x y, L (x, y) = (a₀ x, b₀ y) := by
    intro x y
    have e : ((x, y) : V₁ × V₂) = (x, 0) + (0, y) := by simp
    rw [e, map_add]
    refine Prod.ext ?_ ?_
    · simp [a₀, h₂]
    · simp [b₀, h₁]
  have ha : Function.Bijective a₀ := by
    constructor
    · intro x x' h
      have := L.injective (show L (x, 0) = L (x', 0) by rw [hL, hL, h])
      exact (Prod.mk.inj this).1
    · intro w
      obtain ⟨⟨x, y⟩, hxy⟩ := L.surjective (w, 0)
      rw [hL] at hxy
      exact ⟨x, (Prod.mk.inj hxy).1⟩
  have hb : Function.Bijective b₀ := by
    constructor
    · intro y y' h
      have := L.injective (show L (0, y) = L (0, y') by rw [hL, hL, h])
      exact (Prod.mk.inj this).2
    · intro w
      obtain ⟨⟨x, y⟩, hxy⟩ := L.surjective (0, w)
      rw [hL] at hxy
      exact ⟨y, (Prod.mk.inj hxy).2⟩
  exact ⟨LinearEquiv.ofBijective a₀ ha, LinearEquiv.ofBijective b₀ hb, fun x y => hL x y⟩

end DiagramCentersProof

open DiagramCentersProof in
/-- The splitting of the twisted diagram on connected centres. -/
theorem diagramCenters : DiagramCentersStatement.{u} := by
  intro D D' E A B H G T P C _ hB k _ _
  have hF := centralCoordinates_bijective D' T.e₁.toIntLinearMap T.inj₁ C.firstCover k
  have hS := second_bijective k C
  have hπg := pig_bijective k C
  refine ⟨hF, hS, ?_⟩
  let L := (LinearEquiv.ofBijective _ hS).trans
    ((LinearEquiv.ofBijective _ hπg).trans (LinearEquiv.ofBijective _ hF).symm)
  have hL : ∀ w, diagramFirstCoordinates k T (L w) =
      T.π.toIntLinearMap.baseChange k (C.g.baseChange k (diagramSecondCoordinates k C w)) := by
    intro w
    exact (LinearEquiv.ofBijective _ hF).apply_symm_apply
      ((T.π.toIntLinearMap.baseChange k ∘ₗ C.g.baseChange k) (diagramSecondCoordinates k C w))
  -- the semisimple summand goes to the semisimple summand
  have h₁ : ∀ x, (L (x, 0)).2 = 0 := by
    intro x
    have hmem : x ∈ (LinearMap.range (diagramFirstCoordinates k T ∘ₗ LinearMap.inl k _ _)).comap
        (T.π.toIntLinearMap.baseChange k ∘ₗ C.g.baseChange k ∘ₗ diagramSecondCoordinates k C ∘ₗ
          LinearMap.inl k _ _) := by
      refine (Submodule.span_le.mpr ?_ : _ ≤ _) (mem_span_coroots k hB x)
      rintro _ ⟨j, rfl⟩
      obtain ⟨i, rfl⟩ := P.matchRoot.surjective j
      refine ⟨(P.multiplier i : k) • ((1 : k) ⊗ₜ[ℤ] A.datum.coroot i), ?_⟩
      simp [diagramFirstCoordinates, diagramSecondCoordinates, diagramCentralSum,
        LinearMap.baseChange_tmul, C.lift, coroot_image, Nat.cast_smul_eq_nsmul]
    obtain ⟨y, hy⟩ := hmem
    simp only [LinearMap.comp_apply, LinearMap.inl_apply] at hy
    have : L (x, 0) = (y, 0) := hF.1 ((hL _).trans hy.symm)
    rw [this]
  -- the central summands go to the central summand
  have h₂ : ∀ w, (L (0, w)).1 = 0 := by
    let R : Submodule k (DiagramCenter k H × DiagramCenter k G) :=
      (LinearMap.range (diagramFirstCoordinates k T ∘ₗ LinearMap.inr k _ _)).comap
        (T.π.toIntLinearMap.baseChange k ∘ₗ C.g.baseChange k ∘ₗ diagramSecondCoordinates k C ∘ₗ
          LinearMap.inr k _ _)
    have hu : ∀ u, (u, 0) ∈ R := by
      intro u
      refine mem_of_one_tmul k (R.comap (LinearMap.inl k _ _)) (fun u => ?_) u
      have hw : ∀ i, G.datum.root' (C.barredIndex i) (C.e (C.h u.1)) = 0 := by
        intro i
        rw [← C.second]
        exact mem_centralLattice.mp u.2 _
      refine ⟨(1 : k) ⊗ₜ[ℤ] (⟨_, pi_g_mem_central C _ hw⟩ : centralLattice D'), ?_⟩
      simp [diagramFirstCoordinates, diagramSecondCoordinates, diagramCentralSum,
        LinearMap.baseChange_tmul]
    have hv : ∀ v, (0, v) ∈ R := by
      intro v
      refine mem_of_one_tmul k (R.comap (LinearMap.inr k _ _)) (fun v => ?_) v
      have hw : ∀ i, G.datum.root' (C.barredIndex i) v.1 = 0 :=
        fun i => mem_centralLattice.mp v.2 _
      refine ⟨(1 : k) ⊗ₜ[ℤ] (⟨_, pi_g_mem_central C _ hw⟩ : centralLattice D'), ?_⟩
      simp [diagramFirstCoordinates, diagramSecondCoordinates, diagramCentralSum,
        LinearMap.baseChange_tmul]
    rintro ⟨u, v⟩
    have hmem : (u, v) ∈ R := by simpa using R.add_mem (hu u) (hv v)
    obtain ⟨c, hc⟩ := hmem
    simp only [LinearMap.comp_apply, LinearMap.inr_apply] at hc
    have : L (0, (u, v)) = (0, c) := hF.1 ((hL _).trans hc.symm)
    rw [this]
  obtain ⟨a, b, hab⟩ := block_diag L h₁ h₂
  have hsplit : ∀ x y, T.π.toIntLinearMap.baseChange k (C.g.baseChange k
      (diagramSecondCoordinates k C (a.symm x, b.symm y))) = diagramFirstCoordinates k T (x, y) := by
    intro x y
    rw [← hL, hab, a.apply_symm_apply, b.apply_symm_apply]
  refine ⟨(a.symm, b.symm), ⟨hsplit, fun i => ?_, fun j hj x y => ?_⟩, ?_⟩
  · -- the coroot formula
    have hm0 : (P.multiplier i : k) ≠ 0 := Nat.cast_ne_zero.mpr (multiplier_pos P i).ne'
    have h2 : L ((P.multiplier i : k)⁻¹ • ((1 : k) ⊗ₜ[ℤ] B.datum.coroot (P.matchRoot i)), 0) =
        ((1 : k) ⊗ₜ[ℤ] A.datum.coroot i, 0) := by
      refine hF.1 ((hL _).trans ?_)
      simp [diagramSecondCoordinates, diagramCentralSum, LinearMap.baseChange_tmul, C.lift,
        coroot_image]
      rw [← Nat.cast_smul_eq_nsmul k (P.multiplier i), smul_smul, inv_mul_cancel₀ hm0, one_smul]
    rw [hab, map_zero] at h2
    show a.symm _ = _
    rw [LinearEquiv.symm_apply_eq]
    exact (Prod.mk.inj h2).1.symm
  · -- comparison with any inverse of the fixed-to-quotient map
    have hd := pi_injOn_fixed k T.quotient
      (j (diagramFirstCoordinates k T (x, y)) -
        C.g.baseChange k (diagramSecondCoordinates k C (a.symm x, b.symm y)))
      (by rw [map_sub, hj.1, gk_fixed]) (by rw [map_sub, hj.2, hsplit, sub_self])
    exact sub_eq_zero.mp hd
  · -- uniqueness
    rintro ⟨s', z'⟩ ⟨hsp, -, -⟩
    have hinj : Function.Injective fun w => T.π.toIntLinearMap.baseChange k
        (C.g.baseChange k (diagramSecondCoordinates k C w)) := hπg.1.comp hS.1
    have hxy : ∀ x y, (s' x, z' y) = (a.symm x, b.symm y) :=
      fun x y => hinj ((hsp x y).trans (hsplit x y).symm)
    exact Prod.ext (LinearEquiv.ext fun x => (Prod.mk.inj (hxy x 0)).1)
      (LinearEquiv.ext fun y => (Prod.mk.inj (hxy 0 y)).2)

end Langlands.Endoscopy.Weighted
