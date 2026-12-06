import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerDimensionStatement
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! # The finite dot-action quotient for the Kazhdan–Patterson count -/

namespace Langlands.KazhdanPatterson

variable {r n : ℕ} {c : ℤ}

@[simp] theorem kpDotAction_one (x : Fin r → ℤ) : kpDotAction 1 x = x := by
  funext i
  have h : (Equiv.symm (1 : Equiv.Perm (Fin r))) i = i := rfl
  simp [kpDotAction, h]

theorem kpDotAction_mul (w v : Equiv.Perm (Fin r)) (x : Fin r → ℤ) :
    kpDotAction (w * v) x = kpDotAction w (kpDotAction v x) := by
  funext i
  have h : (Equiv.symm (w * v)) i = v.symm (w.symm i) := rfl
  simp [kpDotAction, h]

@[simp] theorem kpDotAction_sum (w : Equiv.Perm (Fin r)) (x : Fin r → ℤ) :
    ∑ i, kpDotAction w x i = ∑ i, x i := by
  simp only [kpDotAction, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [w.symm.sum_comp x, w.symm.sum_comp (kpWhittakerRho r), sub_add_cancel]

/-- The KP lattice is the kernel of the coordinate congruences of §I.3. -/
def kpWhittakerLattice (r n : ℕ) (c : ℤ) : AddSubgroup (Fin r → ℤ) where
  carrier := {x | IsKPWhittakerLatticeVector n c x}
  zero_mem' := by
    simp [IsKPWhittakerLatticeVector]
  add_mem' {x y} hx hy := by
    intro j
    change (n : ℤ) ∣ (x j + y j) - (2 * c + 1) * ∑ i, (x i + y i)
    rw [Finset.sum_add_distrib, mul_add, add_sub_add_comm]
    exact dvd_add (hx j) (hy j)
  neg_mem' {x} hx := by
    intro j
    change (n : ℤ) ∣ -x j - (2 * c + 1) * ∑ i, -x i
    rw [Finset.sum_neg_distrib]
    convert dvd_neg.mpr (hx j) using 1
    ring

@[simp] theorem mem_kpWhittakerLattice (x : Fin r → ℤ) :
    x ∈ kpWhittakerLattice r n c ↔ IsKPWhittakerLatticeVector n c x := Iff.rfl

theorem mem_kpWhittakerLattice_of_dvd (x : Fin r → ℤ)
    (hx : ∀ i, (n : ℤ) ∣ x i) : x ∈ kpWhittakerLattice r n c := by
  intro j
  exact dvd_sub (hx j) (dvd_mul_of_dvd_right (Finset.dvd_sum fun i _ => hx i) _)

theorem kpWhittakerLattice_dvd_of_sum_eq_zero {x : Fin r → ℤ}
    (hx : x ∈ kpWhittakerLattice r n c) (hs : ∑ i, x i = 0) :
    ∀ i, (n : ℤ) ∣ x i := by
  intro i
  simpa [hs] using hx i

/-- The finite quotient of the integral exponent vectors by the KP lattice. -/
def KPWhittakerLatticeQuotient (r n : ℕ) (c : ℤ) : Type :=
  (Fin r → ℤ) ⧸ kpWhittakerLattice r n c

/-- The class of an integral exponent vector in the KP lattice quotient. -/
def kpWhittakerLatticeClass (r n : ℕ) (c : ℤ) (x : Fin r → ℤ) :
    KPWhittakerLatticeQuotient r n c := QuotientAddGroup.mk x

theorem kpWhittakerLatticeClass_surjective :
    Function.Surjective (kpWhittakerLatticeClass r n c) := QuotientAddGroup.mk_surjective

theorem kpWhittakerLatticeClass_eq_iff (x y : Fin r → ℤ) :
    kpWhittakerLatticeClass r n c x = kpWhittakerLatticeClass r n c y ↔
      y - x ∈ kpWhittakerLattice r n c := by
  change ((x : (Fin r → ℤ) ⧸ kpWhittakerLattice r n c) = (y : (Fin r → ℤ) ⧸ _)) ↔ _
  rw [eq_comm, QuotientAddGroup.eq_iff_sub_mem]

private theorem kpDotAction_sub_mem (w : Equiv.Perm (Fin r)) {x y : Fin r → ℤ}
    (h : y - x ∈ kpWhittakerLattice r n c) :
    kpDotAction w y - kpDotAction w x ∈ kpWhittakerLattice r n c := by
  intro j
  have hs : ∑ i, (kpDotAction w y - kpDotAction w x) i = ∑ i, (y - x) i := by
    simp [Pi.sub_apply, Finset.sum_sub_distrib]
  rw [hs]
  convert h (w.symm j) using 2
  simp only [Pi.sub_apply, kpDotAction]
  abel

instance kpWhittakerLatticeQuotient_mulAction :
    MulAction (Equiv.Perm (Fin r)) (KPWhittakerLatticeQuotient r n c) where
  smul w := Quotient.lift (fun x => kpWhittakerLatticeClass r n c (kpDotAction w x))
    (fun x y h => (kpWhittakerLatticeClass_eq_iff _ _).mpr
      (kpDotAction_sub_mem w ((kpWhittakerLatticeClass_eq_iff x y).mp (Quotient.sound h))))
  one_smul x := by
    obtain ⟨x, rfl⟩ := kpWhittakerLatticeClass_surjective x
    change kpWhittakerLatticeClass r n c (kpDotAction 1 x) = _
    rw [kpDotAction_one]
  mul_smul w v x := by
    obtain ⟨x, rfl⟩ := kpWhittakerLatticeClass_surjective x
    change kpWhittakerLatticeClass r n c (kpDotAction (w * v) x) =
      kpWhittakerLatticeClass r n c (kpDotAction w (kpDotAction v x))
    rw [kpDotAction_mul]

@[simp] theorem kpWhittakerLatticeClass_smul (w : Equiv.Perm (Fin r)) (x : Fin r → ℤ) :
    w • kpWhittakerLatticeClass r n c x = kpWhittakerLatticeClass r n c (kpDotAction w x) := rfl

instance kpWhittakerLatticeQuotient_finite [NeZero n] :
    Finite (KPWhittakerLatticeQuotient r n c) := by
  refine Finite.of_surjective
    (fun a : Fin r → ZMod n => kpWhittakerLatticeClass r n c (fun i => (a i).val)) ?_
  intro x
  obtain ⟨m, rfl⟩ := kpWhittakerLatticeClass_surjective x
  refine ⟨fun i => (m i : ZMod n), (kpWhittakerLatticeClass_eq_iff _ _).mpr ?_⟩
  apply mem_kpWhittakerLattice_of_dvd
  intro i
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp
  simp

/-- A class is fixed by a permutation exactly when its representatives are fixed modulo `n`.
The dot action preserves the coordinate sum, so the lattice congruences for the difference
have zero right-hand side. -/
theorem kpWhittakerLatticeClass_fixed_iff (w : Equiv.Perm (Fin r)) (x : Fin r → ℤ) :
    w • kpWhittakerLatticeClass r n c x = kpWhittakerLatticeClass r n c x ↔
      ∀ i, (n : ℤ) ∣ kpDotAction w x i - x i := by
  rw [eq_comm, kpWhittakerLatticeClass_smul, kpWhittakerLatticeClass_eq_iff]
  refine ⟨fun h => kpWhittakerLattice_dvd_of_sum_eq_zero h ?_, mem_kpWhittakerLattice_of_dvd _⟩
  simp [Finset.sum_sub_distrib]

/-- The free orbits of the dot action on the KP lattice quotient. -/
def KPWhittakerFreeOrbits (r n : ℕ) (c : ℤ) : Type :=
  {o : MulAction.orbitRel.Quotient (Equiv.Perm (Fin r)) (KPWhittakerLatticeQuotient r n c) //
    ∃ x ∈ o.orbit, ∀ w : Equiv.Perm (Fin r), w • x = x → w = 1}

private def kpWhittakerFreeOrbitOfVector (x : {m : Fin r → ℤ // IsKPFreeDotOrbit n m}) :
    KPWhittakerFreeOrbits r n c :=
  ⟨Quotient.mk'' (kpWhittakerLatticeClass r n c x.val), kpWhittakerLatticeClass r n c x.val,
    MulAction.orbitRel.Quotient.mem_orbit.mpr rfl,
    fun w hw => x.property w ((kpWhittakerLatticeClass_fixed_iff w x.val).mp hw)⟩

private theorem kpWhittakerFreeOrbitOfVector_eq_iff
    (x y : {m : Fin r → ℤ // IsKPFreeDotOrbit n m}) :
    kpWhittakerFreeOrbitOfVector (c := c) x = kpWhittakerFreeOrbitOfVector y ↔
      KPDotOrbitImageRel n c x y := by
  change ((⟨_, _⟩ : {o : MulAction.orbitRel.Quotient (Equiv.Perm (Fin r))
    (KPWhittakerLatticeQuotient r n c) // _}) = ⟨_, _⟩) ↔ _
  rw [Subtype.ext_iff]
  change (Quotient.mk'' _ : MulAction.orbitRel.Quotient (Equiv.Perm (Fin r))
    (KPWhittakerLatticeQuotient r n c)) = Quotient.mk'' _ ↔ _
  rw [eq_comm, Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  simp only [KPDotOrbitImageRel, kpWhittakerLatticeClass_smul, kpWhittakerLatticeClass_eq_iff,
    mem_kpWhittakerLattice]

/-- The images counted in Theorem I.3.5 are precisely the free orbits on the quotient by the
lattice. -/
noncomputable def kpWhittakerFreeOrbitsEquiv :
    Quot (KPDotOrbitImageRel (r := r) n c) ≃ KPWhittakerFreeOrbits r n c :=
  Equiv.ofBijective
    (Quot.lift kpWhittakerFreeOrbitOfVector fun x y h =>
      (kpWhittakerFreeOrbitOfVector_eq_iff x y).mpr h) (by
    constructor
    · intro a b
      induction a using Quot.inductionOn with
      | _ x =>
        induction b using Quot.inductionOn with
        | _ y =>
          exact fun h => Quot.sound ((kpWhittakerFreeOrbitOfVector_eq_iff x y).mp h)
    · rintro ⟨o, x, hx, hfree⟩
      obtain ⟨m, rfl⟩ := kpWhittakerLatticeClass_surjective x
      let a : {m : Fin r → ℤ // IsKPFreeDotOrbit n m} :=
        ⟨m, fun w hw => hfree w ((kpWhittakerLatticeClass_fixed_iff w m).mpr hw)⟩
      exact ⟨Quot.mk _ a, Subtype.ext (MulAction.orbitRel.Quotient.mem_orbit.mp hx)⟩)

theorem kpFreeDotOrbitImageCount_eq_card_freeOrbits :
    kpFreeDotOrbitImageCount r n c = Nat.card (KPWhittakerFreeOrbits r n c) :=
  Nat.card_congr kpWhittakerFreeOrbitsEquiv

end Langlands.KazhdanPatterson
