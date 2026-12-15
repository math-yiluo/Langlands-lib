import Langlands.BaseChange.Unitary.PrincipalSeriesWeightTrace
import Langlands.BaseChange.WeylSphericalTraceReplacement

/-! # Character expansion for a lattice acting on a finite-dimensional space -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open BaseChange Multiplicative Module.End Classical

variable {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "L" => Multiplicative (Fin r → ℤ)
local notation "e" => fun i : Fin r => ofAdd (Pi.single i 1 : Fin r → ℤ)

private theorem trace_recurrence (f : L → ℂ) (z : Fin r → ℂˣ)
    (hf : ∀ i w, f (w * (e) i) = (z i : ℂ) * f w) (w : L) :
    f w = tupleWeightCharacter z w * f 1 := by
  let χ := tupleWeightCharacter z
  let S : AddSubgroup (Fin r → ℤ) := {
    carrier := {a | ∀ b : L, f (b * ofAdd a) = χ (ofAdd a) * f b}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb c
      rw [ofAdd_add, ← mul_assoc, hb, ha, map_mul]
      ring
    neg_mem' := by
      intro a ha b
      have h := ha (b * (ofAdd a)⁻¹)
      rw [inv_mul_cancel_right] at h
      rw [ofAdd_neg, h, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] }
  have he (i : Fin r) : Pi.single i (1 : ℤ) ∈ S := by
    intro b
    simpa only [χ, tupleWeightCharacter_single] using hf i b
  have hw : w.toAdd ∈ S := by
    have heq : w.toAdd = ∑ i, w.toAdd i • (Pi.single i (1 : ℤ) : Fin r → ℤ) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij.symm]
    rw [heq]
    exact S.sum_mem fun i _ => S.zsmul_mem (he i) _
  simpa only [ofAdd_toAdd, one_mul] using hw 1

variable (ρ : Multiplicative (Fin r → ℤ) →* Module.End ℂ V)

private def joint (z : Fin r → ℂ) : Submodule ℂ V :=
  ⨅ i, (ρ ((e) i)).maxGenEigenspace (z i)

private theorem comm (x y : L) : Commute (ρ x) (ρ y) := by
  change ρ x * ρ y = ρ y * ρ x
  rw [← map_mul, ← map_mul, mul_comm]

private theorem stable (z : Fin r → ℂ) (w : L) : Set.MapsTo (ρ w) (joint ρ z) (joint ρ z) := by
  intro x hx
  exact (Submodule.mem_iInf _).mpr fun i => mapsTo_maxGenEigenspace_of_comm (comm ρ ((e) i) w)
    (z i) ((Submodule.mem_iInf _).mp hx i)

private def block (z : Fin r → ℂ) : L →* Module.End ℂ (joint ρ z) where
  toFun w := (ρ w).restrict fun _ hx => stable ρ z w hx
  map_one' := by
    ext x
    change ρ 1 x.val = x.val
    rw [map_one, Module.End.one_apply]
  map_mul' x y := by
    ext a
    change ρ (x * y) a.val = ρ x (ρ y a.val)
    rw [map_mul, Module.End.mul_apply]

variable [FiniteDimensional ℂ V]

private theorem trace_block (z : Fin r → ℂˣ) (w : L) :
    let W := joint ρ (fun i => (z i : ℂ))
    LinearMap.trace ℂ W (block ρ (fun i => (z i : ℂ)) w) =
      tupleWeightCharacter z w * (Module.finrank ℂ W : ℂ) := by
  intro W
  let B := block ρ (fun i => (z i : ℂ))
  have hnil (i : Fin r) : IsNilpotent (B ((e) i) - algebraMap ℂ _ (z i : ℂ)) := by
    let T := ρ ((e) i)
    let A := T - algebraMap ℂ _ (z i : ℂ)
    have hs : ∀ x ∈ W, A x ∈ W := by
      intro x hx
      unfold A
      rw [Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
        LinearMap.smul_apply, Module.End.one_apply]
      exact W.sub_mem (stable ρ (fun j => (z j : ℂ)) ((e) i) hx) (W.smul_mem _ hx)
    have he : B ((e) i) - algebraMap ℂ _ (z i : ℂ) = A.restrict hs := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext x
      simp only [A, Algebra.algebraMap_eq_smul_one]
      rfl
    rw [he]
    refine ⟨maxGenEigenspaceIndex T (z i : ℂ), LinearMap.ext fun x => Subtype.ext ?_⟩
    have hx : x.val ∈ T.maxGenEigenspace (z i : ℂ) := (Submodule.mem_iInf _).mp x.2 i
    rw [maxGenEigenspace_eq, mem_genEigenspace_nat] at hx
    rw [Module.End.pow_restrict, LinearMap.restrict_apply, LinearMap.zero_apply,
      ZeroMemClass.coe_zero]
    simpa only [A, Algebra.algebraMap_eq_smul_one] using LinearMap.mem_ker.mp hx
  have hr (i : Fin r) (u : L) : LinearMap.trace ℂ W (B (u * (e) i)) =
      (z i : ℂ) * LinearMap.trace ℂ W (B u) := by
    rw [map_mul, Module.End.mul_eq_comp]
    exact LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent _ (comm B u _) (hnil i)
  simpa only [map_one, LinearMap.trace_one] using
    trace_recurrence (fun u => LinearMap.trace ℂ W (B u)) z hr w

omit [FiniteDimensional ℂ V] in
private theorem joint_indep : iSupIndep (joint ρ) :=
  independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun i => ρ ((e) i))
    (fun i j c => mapsTo_maxGenEigenspace_of_comm (comm ρ ((e) j) ((e) i)) c)

/-- The multiplicity of a lattice character on a simultaneous generalized eigenspace. -/
def kpLatticeMultiplicity (z : Fin r → ℂˣ) : ℕ :=
  Module.finrank ℂ (⨅ i, (ρ ((e) i)).maxGenEigenspace (z i : ℂ) : Submodule ℂ V)

private theorem finite_support : (Function.support (kpLatticeMultiplicity ρ)).Finite := by
  have hfin : {z | joint ρ z ≠ ⊥}.Finite := by
    let := (joint_indep ρ).fintypeNeBotOfFiniteDimensional
    exact Set.finite_coe_iff.mp (Finite.of_fintype {z // joint ρ z ≠ ⊥})
  refine (hfin.preimage fun z _ w _ h => funext fun i => Units.ext (congrFun h i)).subset ?_
  intro z hz hbot
  exact hz (Submodule.finrank_eq_zero.mpr hbot)

/-- The lattice exponent multiset, counted with generalized multiplicities. -/
def kpLatticeExponents : Multiset (Fin r → ℂˣ) :=
  (Finsupp.ofSupportFinite _ (finite_support ρ)).toMultiset

theorem count_kpLatticeExponents (z : Fin r → ℂˣ) :
    (kpLatticeExponents ρ).count z = kpLatticeMultiplicity ρ z := by
  rw [kpLatticeExponents, Finsupp.count_toMultiset, Finsupp.ofSupportFinite_coe]

private theorem internal_joint : DirectSum.IsInternal fun z : (kpLatticeExponents ρ).toFinset =>
    joint ρ (fun i => (z.val i : ℂ)) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((joint_indep ρ).comp (f := fun z : (kpLatticeExponents ρ).toFinset => fun i => (z.val i : ℂ))
      (fun z w h => Subtype.ext (funext fun i => Units.ext (congrFun h i)))) ?_
  have htop : ⨆ z, joint ρ z = ⊤ :=
    iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      (fun i => ρ ((e) i)) (fun i j _ => comm ρ _ _) (fun i => (ρ ((e) i)).iSup_maxGenEigenspace_eq_top)
  refine eq_top_iff.mpr (htop.symm.le.trans (iSup_le fun z => ?_))
  by_cases hz : joint ρ z = ⊥
  · rw [hz]; exact bot_le
  have hn (i : Fin r) : z i ≠ 0 := by
    intro hi
    apply hz
    refine eq_bot_iff.mpr fun x hx => ?_
    have hx' : x ∈ (ρ ((e) i)).maxGenEigenspace (z i) := (Submodule.mem_iInf _).mp hx i
    rw [hi, mem_maxGenEigenspace] at hx'
    obtain ⟨k, hk⟩ := hx'
    rw [zero_smul, sub_zero] at hk
    exact (Module.End.isUnit_iff _ |>.mp ((Group.isUnit ((e) i)).map ρ |>.pow k)).1
      (hk.trans (map_zero _).symm)
  let u := fun i => Units.mk0 _ (hn i)
  have hu : u ∈ (kpLatticeExponents ρ).toFinset := by
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, count_kpLatticeExponents]
    exact Nat.pos_of_ne_zero fun h => hz (Submodule.finrank_eq_zero.mp h)
  exact le_iSup_of_le (⟨u, hu⟩ : (kpLatticeExponents ρ).toFinset) le_rfl

/-- The trace is the sum of the lattice characters, including repetitions. -/
theorem trace_eq_kpLatticeExponents (w : L) :
    LinearMap.trace ℂ V (ρ w) =
      ((kpLatticeExponents ρ).map (fun z => tupleWeightCharacter z w)).sum := by
  rw [BaseChange.Unitary.trace_eq_sum_fixed_of_mapsTo (internal_joint ρ) id
    (f := ρ w) (fun z => stable ρ (fun i => (z.val i : ℂ)) w),
    Finset.sum_multiset_map_count, ← Finset.sum_attach (kpLatticeExponents ρ).toFinset]
  apply Fintype.sum_equiv (Equiv.subtypeUnivEquiv (p := fun z : (kpLatticeExponents ρ).toFinset => id z = z) fun _ => rfl)
  intro z
  change LinearMap.trace ℂ _ (block ρ (fun i => (z.val.val i : ℂ)) w) =
    (kpLatticeExponents ρ).count z.val.val • tupleWeightCharacter z.val.val w
  rw [trace_block ρ z.val.val, count_kpLatticeExponents, nsmul_eq_mul, mul_comm]
  rfl

end Langlands.KazhdanPatterson
