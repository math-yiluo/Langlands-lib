import Langlands.Ngo.Counting.LocalFrobenius
import Langlands.GaloisCohomology.Local.Unramified
import Langlands.Weil.Local.SepClosedTopology
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! # Lifting geometric Frobenius and detecting fixed points -/

namespace Langlands.Ngo.Counting

open ValuativeRel LocalGalois.SepClosed Endoscopy.TwistedConjugacy Function
open ProfiniteCohomology Weil.Local.SepClosed

universe u v w

/-- Pull back the nonnegative powers and cyclic quotients of the generator
through an open degree map. -/
theorem isFrobeniusLift_of_degree {Γ Δ : Type*} [Group Γ] [TopologicalSpace Γ]
    [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ] [IsTopologicalGroup Δ]
    (I : Subgroup Γ) (d : Γ →ₜ* Δ) (hd : IsOpenMap d) (hk : d.toMonoidHom.ker = I)
    (Fr : Γ) (h : IsZHatGenerator (d Fr)) : IsFrobeniusLift I Fr := by
  constructor
  · have hpow : DenseRange (fun n : ℕ => d Fr ^ n) := denseRange_zpow_iff_pow.mp h.dense
    refine (Dense.preimage hpow hd).mono ?_
    rintro g ⟨n, hn⟩
    change d Fr ^ n = d g at hn
    have hi : (Fr ^ n)⁻¹ * g ∈ I := by
      rw [← hk, MonoidHom.mem_ker]
      change d ((Fr ^ n)⁻¹ * g) = 1
      rw [map_mul, map_inv, map_pow, hn, inv_mul_cancel]
    exact ⟨n, ⟨_, hi⟩, (mul_inv_cancel_left _ _).symm⟩
  · intro n hn
    obtain ⟨v, hv, hvFr⟩ := h.exists_hom n hn
    refine ⟨v.comp d.toMonoidHom,
      (Langlands.MonoidHom.isLocallyConstant_of_isOpen_ker v hv).comp_continuous
        d.continuous_toFun, hvFr, fun i => ?_⟩
    have hi : d i.val = 1 := MonoidHom.mem_ker.mp (hk.symm ▸ i.property)
    change v (d i.val) = 1
    rw [hi, map_one]

/-- The action on inertia invariants is periodic on each element, and its
fixed points agree with the invariants of the whole group. -/
theorem IsFrobeniusLift.invariantAction {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] {I : Subgroup Γ} [hI : I.Normal]
    {Fr : Γ} (h : IsFrobeniusLift I Fr) (A : Type*) [Group A] [MulDistribMulAction Γ A]
    (ha : ∀ a : A, IsLocallyConstant (fun g : Γ => g • a)) :
    let U := fixedGroup I A
    ∃! ρ : U ≃* U, (∀ a, (ρ a).val = Fr • a.val) ∧
      (∀ a, ∃ n : ℕ, 0 < n ∧ IsPeriodicPt ρ n a) ∧
      ∀ a, ρ a = a ↔ a.val ∈ fixedGroup Γ A := by
  intro U
  have stable (g : Γ) (a : U) : g • a.val ∈ U := by
    intro i
    change i.val • g • a.val = g • a.val
    have hi := hI.conj_mem i.val i.property g⁻¹
    rw [inv_inv] at hi
    have hfix : (g⁻¹ * i.val * g) • a.val = a.val := a.property ⟨_, hi⟩
    simpa only [mul_smul, smul_inv_smul] using congrArg (g • ·) hfix
  let ρ : U ≃* U :=
    { toFun := fun a => ⟨_, stable Fr a⟩
      invFun := fun a => ⟨_, stable Fr⁻¹ a⟩
      left_inv := fun a => Subtype.ext (inv_smul_smul Fr a.val)
      right_inv := fun a => Subtype.ext (smul_inv_smul Fr a.val)
      map_mul' := fun a b => Subtype.ext (smul_mul' Fr a.val b.val) }
  have hpow (a : U) (n : ℕ) : (ρ^[n] a).val = Fr ^ n • a.val := by
    induction n with
    | zero => rw [iterate_zero_apply, pow_zero, one_smul]
    | succ n ih => rw [iterate_succ_apply', pow_succ', mul_smul, ← ih]; rfl
  refine ⟨ρ, ⟨fun _ => rfl, fun a => ?_, fun a => ?_⟩, fun ψ hψ => ?_⟩
  · obtain ⟨n, hn, hna⟩ := exists_pow_mem_of_isOpen (MulAction.stabilizer Γ a.val)
      ((ha a.val).isOpen_fiber a.val) Fr
    exact ⟨n, hn, Subtype.ext ((hpow a n).trans hna)⟩
  · refine ⟨fun he g => ?_, fun hg => Subtype.ext (hg Fr)⟩
    suffices heq : (fun k : Γ => k • a.val) = const Γ a.val from congrFun heq g
    apply Langlands.IsLocallyConstant.eq_of_eqOn_dense (ha a.val)
      (IsLocallyConstant.of_constant _ (fun _ _ => rfl)) h.1
    rintro _ ⟨n, i, rfl⟩
    have hi : i.val • a.val = a.val := a.property i
    change (Fr ^ n * i.val) • a.val = a.val
    rw [mul_smul, hi, ← hpow, (IsFixedPt.iterate he n).eq]
  · exact MulEquiv.ext fun a => Subtype.ext (hψ.1 a)

/-- Geometric Frobenius has degree one in the residue quotient of the local
Galois group, so the two general arguments apply. -/
theorem localFrobenius : LocalFrobeniusStatement.{u,v,w} := by
  intro F K _ _ _ _ _ _ _ I f σ
  have : IsSepClosed K := IsSepClosure.sep_closed F
  refine ⟨absoluteResidueHom_surjective F K σ, fun Fr hFr => ?_⟩
  have hdeg : localResidueDegree F K Fr = Weil.frobenius (Multiplicative.ofAdd (1 : ℤ)) := by
    change Galois.FiniteField.profiniteEquivalence 𝓀[F] (f Fr) = _
    rw [hFr]
    exact Galois.FiniteField.profiniteEquivalence_geometric 𝓀[F]
  have h := isFrobeniusLift_of_degree I (localResidueDegree F K)
    (localResidueDegree_isOpenMap F K) (localResidueDegree_ker F K) Fr
    (by rw [hdeg]; exact isZHatGenerator_frobenius_one)
  exact ⟨h, fun A _ _ ha => h.invariantAction A ha⟩

end Langlands.Ngo.Counting
