import Langlands.Cohomology.Profinite.H1Torsion
import Mathlib.Data.Nat.Periodic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Generator values of continuous one-cocycles

The partial sums on natural powers descend modulo a positive integer as soon as
that partial norm vanishes. Compactness lets us check the cocycle identity on
these powers alone.
-/

namespace Langlands.ProfiniteCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G) (σ : G)

private def normSum (a : A) (n : ℕ) : A :=
  ∑ i ∈ Finset.range n, A.ρ (σ ^ i) a

private lemma normSum_add (a : A) (m n : ℕ) :
    normSum A σ a (m + n) = normSum A σ a m + A.ρ (σ ^ m) (normSum A σ a n) := by
  simp only [normSum, Finset.sum_range_add, map_sum, pow_add, map_mul, Module.End.mul_apply]

/-- Group the terms into blocks of length `r` when `σ ^ r` fixes `a`. -/
private lemma normSum_mul {a : A} {r : ℕ} (hr : A.ρ (σ ^ r) a = a) (m : ℕ) :
    normSum A σ a (m * r) = m • normSum A σ a r := by
  have hper : Function.Periodic (fun i : ℕ => A.ρ (σ ^ i) a) r := by
    intro i
    simp only [pow_add, map_mul, Module.End.mul_apply, hr]
  induction m with
  | zero => simp [normSum]
  | succ m ih =>
    rw [Nat.succ_mul, succ_nsmul]
    unfold normSum at ih ⊢
    rw [Finset.sum_range_add, ih]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_comm]
    exact hper.nat_mul m i

private lemma normSum_sub (b : A) (r : ℕ) :
    normSum A σ ((A.ρ σ - 1) b) r = A.ρ (σ ^ r) b - b := by
  unfold normSum
  rw [LinearMap.sub_apply, Module.End.one_apply]
  simp_rw [map_sub, ← Module.End.mul_apply, ← map_mul, ← pow_succ]
  simpa only [pow_zero, map_one, Module.End.one_apply] using
    Finset.sum_range_sub (fun i => A.ρ (σ ^ i) b) r

private lemma mkQ_normSum (a : A) (n : ℕ) :
    (LinearMap.range (A.ρ σ - 1)).mkQ (normSum A σ a n) =
      n • (LinearMap.range (A.ρ σ - 1)).mkQ a := by
  let q := (LinearMap.range (A.ρ σ - 1)).mkQ
  have hσ (x : A) : q (A.ρ σ x) = q x := (Submodule.Quotient.eq _).2 ⟨x, rfl⟩
  have hpow (i : ℕ) : q (A.ρ (σ ^ i) a) = q a := by
    induction i with
    | zero => rw [pow_zero, map_one, Module.End.one_apply]
    | succ i ih => rw [pow_succ', map_mul, Module.End.mul_apply, hσ, ih]
  change q (normSum A σ a n) = n • q a
  simp only [normSum, map_sum, hpow, Finset.sum_const, Finset.card_range]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsSmoothRep A]

/-- A coinvariant class has finite order exactly when a positive norm of its
representative vanishes. This part does not require density of the powers. -/
theorem hasVanishingNorm_iff_isOfFinAddOrder (a : A) :
    HasVanishingNorm A σ a ↔ IsOfFinAddOrder
      (Submodule.Quotient.mk a : A ⧸ LinearMap.range (A.ρ σ - 1)) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero, ← Submodule.mkQ_apply]
  constructor
  · rintro ⟨n, hn, hzero⟩
    refine ⟨n, hn, ?_⟩
    change normSum A σ a n = 0 at hzero
    rw [← mkQ_normSum, hzero, map_zero]
  · rintro ⟨m, hm, hzero⟩
    rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
    obtain ⟨b, hb⟩ := hzero
    obtain ⟨r, hr, hra, hrb⟩ := exists_pow_mem_of_isOpen
      (vectorStabilizer A.ρ a ⊓ vectorStabilizer A.ρ b)
      ((IsSmoothRep.isOpen_stabilizer A a).inter (IsSmoothRep.isOpen_stabilizer A b)) σ
    change A.ρ (σ ^ r) a = a at hra
    change A.ρ (σ ^ r) b = b at hrb
    refine ⟨m * r, Nat.mul_pos hm hr, ?_⟩
    change normSum A σ a (m * r) = 0
    calc
      _ = m • normSum A σ a r := normSum_mul A σ hra m
      _ = normSum A σ (m • a) r := by simp only [normSum, Finset.smul_sum, map_nsmul]
      _ = 0 := by rw [← hb, normSum_sub, hrb, sub_self]

/-- A continuous one-cocycle vanishes at some positive power of any element. -/
theorem hasVanishingNorm_cocycleFun (z : cocycles A 1) :
    HasVanishingNorm A σ (cocycleFun A z fun _ => σ) := by
  let F (g : G) := cocycleFun A z fun _ => g
  have hmul (g h : G) : F (g * h) = A.ρ g (F h) + F g :=
    cocycle_mul_of_d_eq_zero (d_cocycleFun A z) g h
  have h1 : F 1 = 0 := by simpa using hmul 1 1
  have hpow (n : ℕ) : F (σ ^ n) = normSum A σ (F σ) n := by
    induction n with
    | zero => simp [normSum, h1]
    | succ n ih =>
      rw [pow_succ, hmul, ih, add_comm]
      exact (Finset.sum_range_succ _ n).symm
  have hlc : IsLocallyConstant F :=
    (isLocallyConstant_cocycleFun A z).comp_continuous (continuous_pi fun _ => continuous_id)
  have hnear := (IsLocallyConstant.iff_eventually_eq F).1 hlc 1
  obtain ⟨n, hn, heq⟩ := Filter.frequently_atTop.1
    ((mapClusterPt_one_atTop_pow σ).frequently hnear) 1
  exact ⟨n, hn, (hpow n).symm.trans (heq.trans h1)⟩

variable {σ}

/-- A positive zero of the partial sums gives a continuous cocycle with the
specified generator value. -/
theorem IsZHatGenerator.exists_cocycle_of_hasVanishingNorm (hσ : IsZHatGenerator σ)
    {a : A} (ha : HasVanishingNorm A σ a) :
    ∃ z : cocycles A 1, cocycleFun A z (fun _ => σ) = a := by
  obtain ⟨n, hn, hzero⟩ := ha
  change normSum A σ a n = 0 at hzero
  have hper : Function.Periodic (normSum A σ a) n := by
    intro m
    rw [normSum_add, hzero, map_zero, add_zero]
  obtain ⟨φ, hopen, hφ⟩ := hσ.exists_hom n hn
  let F (g : G) := normSum A σ a (Multiplicative.toAdd (φ g)).val
  have hpow (i : ℕ) : F (σ ^ i) = normSum A σ a i := by
    unfold F
    rw [map_pow, hφ, toAdd_pow, toAdd_ofAdd, nsmul_one, ZMod.val_natCast, hper.map_mod_nat]
  have hlc : IsLocallyConstant F :=
    (MonoidHom.isLocallyConstant_of_isOpen_ker φ hopen).comp
      (fun t => normSum A σ a (Multiplicative.toAdd t).val)
  let f : (Fin 1 → G) → A := fun x => F (x 0)
  have hf : IsLocallyConstant f := hlc.comp_continuous (continuous_apply 0)
  have hdense : DenseRange (fun i : ℕ => σ ^ i) := denseRange_zpow_iff_pow.mp hσ.dense
  have hd : (inhomogeneousCochains.d A 1).hom f = 0 := by
    refine IsLocallyConstant.eq_of_eqOn_dense (isLocallyConstant_d A hf)
      (IsLocallyConstant.const 0)
      (s := Set.univ.pi fun _ => Set.range (fun i : ℕ => σ ^ i))
      (dense_pi Set.univ fun _ _ => hdense) ?_
    intro x hx
    obtain ⟨i, hi⟩ := hx 0 (Set.mem_univ _)
    obtain ⟨j, hj⟩ := hx 1 (Set.mem_univ _)
    rw [inhomogeneousD_one_apply, ← hi, ← hj]
    change A.ρ (σ ^ i) (F (σ ^ j)) - F (σ ^ i * σ ^ j) + F (σ ^ i) = 0
    rw [← pow_add, hpow, hpow, hpow, normSum_add]
    abel
  let c : locallyConstantCochains A 1 := ⟨f, hf⟩
  have hc : ((cochains A).d 1 2).hom c = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, cochains_d]
    exact Subtype.ext hd
  refine ⟨(cochains A).cyclesMk c 2 (by simp) hc, ?_⟩
  have heq : cocycleFun A ((cochains A).cyclesMk c 2 (by simp) hc) = f :=
    congrArg Subtype.val ((cochains A).i_cyclesMk c 2 (by simp) hc)
  rw [heq]
  change F σ = a
  simpa [normSum] using hpow 1

/-- Evaluation at a generator of `ℤ̂`-type identifies the image of continuous
first cohomology with the torsion in the coinvariants. -/
theorem h1EvalTorsion : H1EvalTorsionStatement.{u} := by
  intro k G _ _ _ _ _ σ hσ A _
  have hval (a : A) : (∃ z : cocycles A 1, cocycleFun A z (fun _ => σ) = a) ↔
      HasVanishingNorm A σ a := by
    constructor
    · rintro ⟨z, rfl⟩
      exact hasVanishingNorm_cocycleFun A σ z
    · exact hσ.exists_cocycle_of_hasVanishingNorm A
  refine ⟨fun a => ⟨hval a, hasVanishingNorm_iff_isOfFinAddOrder A σ a⟩, ?_⟩
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((cochains A).homologyπ 1)).1
      inferInstance x
    change IsOfFinAddOrder ((H1Eval A σ).hom ((cohomologyπ A 1).hom z))
    rw [H1Eval_cohomology_class_apply, ← hasVanishingNorm_iff_isOfFinAddOrder]
    exact hasVanishingNorm_cocycleFun A σ z
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← hasVanishingNorm_iff_isOfFinAddOrder, ← hval]
    rintro ⟨z, rfl⟩
    exact ⟨(cohomologyπ A 1).hom z, H1Eval_cohomology_class_apply A σ z⟩

end Langlands.ProfiniteCohomology
