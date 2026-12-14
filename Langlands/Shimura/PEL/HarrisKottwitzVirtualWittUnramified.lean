import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittRoots
import Langlands.Shimura.Unitary.KottwitzLocalTestDatum
import Langlands.Shimura.Unitary.KottwitzFrobeniusOrbits
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof
import Mathlib.RingTheory.Henselian

/-! # The unramified coefficient field in rational Witt vectors -/

noncomputable section

open IsLocalRing Polynomial Langlands.Weil.Local

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt

open KottwitzLocal KottwitzDual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private theorem lift_root (A : Type) [CommRing A] [IsLocalRing A]
    [HenselianRing A (maximalIdeal A)] [Finite (ResidueField A)]
    {m : ℕ} (hm : m ≠ 0) (hcard : Nat.card (ResidueField A) - 1 = m)
    (hu : (m : ResidueField A) ≠ 0) : ∃ a : A, IsPrimitiveRoot a m := by
  obtain ⟨z, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ResidueField A)ˣ)
  rw [Nat.card_units, hcard] at hz
  have hz' : IsPrimitiveRoot (z : ResidueField A) m :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hz)
  obtain ⟨b, hb⟩ := residue_surjective (z : ResidueField A)
  have he : (X ^ m - C (1 : A)).eval b ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff]
    simp [hb, hz'.pow_eq_one]
  have hd : IsUnit (Ideal.Quotient.mk (maximalIdeal A) ((X ^ m - C (1 : A)).derivative.eval b)) := by
    change IsUnit (residue A _)
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_natCast,
      eval_pow, eval_X, map_mul, map_natCast, map_pow, hb]
    exact (isUnit_iff_ne_zero.mpr hu).mul (z.isUnit.pow _)
  obtain ⟨a, ha, hab⟩ := HenselianRing.is_henselian _ (monic_X_pow_sub_C (1 : A) hm) b he hd
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero, hb] at hab
  refine ⟨a, ?_, fun l hl => hz'.dvd_of_pow_eq_one l ?_⟩
  · simpa [Polynomial.IsRoot, sub_eq_zero] using ha
  · rw [← hab, ← map_pow, hl, map_one]

variable {p r : ℕ} [Fact p.Prime]

private theorem gen {J : Type} [Field J] [Algebra ℚ_[p] J] [FiniteDimensional ℚ_[p] J]
    (f : J ≃ₐ[ℚ_[p]] J) (hf : Module.finrank ℚ_[p] J = r)
    {a : J} (ha : IsPrimitiveRoot a (p ^ r - 1)) (hfa : f a = a ^ p) :
    Algebra.adjoin ℚ_[p] ({a} : Set J) = ⊤ := by
  have hp := (Fact.out : p.Prime)
  have he (i : ℕ) : (f ^ i) a = a ^ (p ^ i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, hfa, map_pow, ih, ← pow_mul, pow_succ]
  let S := Algebra.adjoin ℚ_[p] ({a} : Set J)
  let g : Fin r → (S →ₐ[ℚ_[p]] J) := fun i => (f ^ i.val).toAlgHom.comp S.val
  have hinj : Function.Injective g := by
    intro i j hij
    have h := DFunLike.congr_fun hij (⟨a, Algebra.subset_adjoin (Set.mem_singleton a)⟩ : S)
    change (f ^ i.val) a = (f ^ j.val) a at h
    rw [he, he] at h
    have hlt (n : Fin r) : p ^ n.val - 1 < p ^ r - 1 := by
      have := pow_lt_pow_right₀ hp.one_lt n.isLt
      have : 0 < p ^ n.val := pow_pos hp.pos _
      omega
    apply Fin.ext
    apply Nat.pow_right_injective hp.two_le
    have h' : a ^ (p ^ i.val - 1) = a ^ (p ^ j.val - 1) := by
      apply mul_right_cancel₀ (ha.ne_zero (by have := hlt i; omega))
      rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel (pow_pos hp.pos _),
        Nat.sub_add_cancel (pow_pos hp.pos _), h]
    have := ha.pow_inj (hlt i) (hlt j) h'
    have hi := pow_pos hp.pos i.val
    have hj := pow_pos hp.pos j.val
    change p ^ i.val = p ^ j.val
    omega
  have hcard := (Nat.card_le_card_of_injective g hinj).trans (card_algHom_le_finrank ℚ_[p] S J)
  rw [Nat.card_fin] at hcard
  apply Algebra.toSubmodule_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (hf.le.trans (hcard.trans_eq S.finrank_toSubmodule.symm))

variable (U : FrobeniusExtension.{0} p r)

private theorem prime_to_p (hr : 0 < r) : ¬ p ∣ p ^ r - 1 := by
  intro h
  have hd := dvd_pow_self p hr.ne'
  have h₀ : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos _
  have := (Nat.dvd_add_right h).mp (show p ∣ p ^ r - 1 + 1 by rwa [Nat.sub_add_cancel h₀])
  exact (Fact.out : p.Prime).not_dvd_one this

private theorem primitive : ∃ a : U.field.Carrier, IsPrimitiveRoot a (p ^ r - 1) := by
  let T := U.localData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := IsTopologicalAddGroup.rightUniformSpace U.field.Carrier
  have := isUniformAddGroup_of_addCommGroup (G := U.field.Carrier)
  have := T.residueCharP
  have := T.finite_residueField
  have hd := U.localData.ramificationIndex_mul_residueDegree
  rw [U.unramified, one_mul, U.cyclic.2.1] at hd
  have hc : T.residueCardinality = p ^ r := T.residueCardinality_eq_pow.trans (by rw [show T.residueDegree = r from hd])
  have hm : p ^ r - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (hc ▸ T.residueCardinality_gt_one)
  obtain ⟨z, hz⟩ := lift_root T.Integers hm (congrArg (· - 1) hc)
    (fun h => prime_to_p U.cyclic.pos ((CharP.cast_eq_zero_iff T.ResidueField p _).mp h))
  exact ⟨_, hz.map_of_injective (f := T.Integers.subtype) Subtype.val_injective⟩

section Arithmetic

local instance topology (F : PadicField.{0} p) : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance valRel (F : PadicField.{0} p) : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance localFld (F : PadicField.{0} p) : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance charZero (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier
local instance normed (F : PadicField.{0} p) : NontriviallyNormedField F.Carrier :=
  LocalGalois.localNormedField F.Carrier
local instance ultra (F : PadicField.{0} p) : IsUltrametricDist F.Carrier :=
  LocalGalois.localNormedField_ultrametric F.Carrier
local instance complete (F : PadicField.{0} p) : CompleteSpace F.Carrier :=
  LocalGalois.localNormedField_complete F.Carrier

private theorem unit_closure {m : ℕ} (hm : ¬ p ∣ m) :
    IsUnit (m : LocalGalois.closureIntegers (PadicField.rational p).Carrier) := by
  let F := PadicField.rational p
  let T := F.canonicalTopologicalData
  have := T.residueCharP
  have hu : IsUnit (m : T.Integers) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast, Ne, CharP.cast_eq_zero_iff T.ResidueField p]
    exact hm
  let j : T.Integers →+* LocalGalois.closureIntegers F.Carrier :=
    ((algebraMap ℚ_[p] (PadicAlgCl p)).comp T.Integers.subtype).codRestrict _ (by
      intro x
      apply mem_closureIntegers_of_norm_le_one
      change ‖algebraMap ℚ_[p] (PadicAlgCl p) (x.val : ℚ_[p])‖ ≤ 1
      rw [norm_algebraMap']
      exact (rational_mem_integer_iff _).mp x.property)
  simpa only [map_natCast] using hu.map j

private theorem arithmetic_root {m : ℕ} (hm : ¬ p ∣ m) (y : PadicAlgCl p) (hy : y ^ m = 1) :
    (geometricFrobenius p).symm y = y ^ p := by
  let F := PadicField.rational p
  have hm₀ : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  have hyn : ‖y‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg y) hm₀, ← norm_pow, hy, norm_one]
  let Y : LocalGalois.closureIntegers F.Carrier := ⟨y, mem_closureIntegers_of_norm_le_one y hyn⟩
  let τ := (localProjection F (localGeometricFrobenius F))⁻¹
  let t := LocalGalois.integerAut F.Carrier (AlgebraicClosure F.Carrier) τ
  have hY : Y ^ m = 1 := by
    apply Subtype.ext
    exact hy
  have ht : t Y = Y ^ p := by
    apply LocalGalois.Separable.eq_of_pow_eq_one_of_sub_mem (unit_closure hm)
    · rw [← map_pow, hY, map_one]
    · rw [pow_right_comm, hY, one_pow]
    · rw [← residue_eq_zero_iff, map_sub, map_pow, sub_eq_zero]
      have h := residue_integerAut_inv_pow (PadicField.rational p) 1 Y
      rw [pow_one, rational_residueCardinality, pow_one] at h
      exact h
  exact congrArg Subtype.val ht

end Arithmetic

/-- The arithmetic Frobenius of the unramified field acts on a primitive
root of order `p ^ r - 1` generating the entire field. -/
def unramifiedGenerator : RootGenerator p U.frobenius (p ^ r - 1) := by
  let a := (primitive U).choose
  have ha := (primitive U).choose_spec
  have hf : U.frobenius a = a ^ p := by
    apply U.embedding.injective
    change U.embedding (U.frobenius a) = U.embedding (a ^ p)
    rw [U.arithmetic, map_pow]
    apply arithmetic_root (prime_to_p U.cyclic.pos)
    rw [← map_pow, ha.pow_eq_one, map_one]
  exact ⟨a, ha, gen U.frobenius U.cyclic.2.1 ha hf, hf⟩

/-- The prescribed unramified extension embeds as the period-`r` scalars. -/
def unramified (k : Type) [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k] :
    PeriodicEmbedding p k U.frobenius r := by
  haveI : NeZero (p ^ r - 1) := ⟨fun h => prime_to_p (p := p) U.cyclic.pos (h ▸ dvd_zero _)⟩
  exact ofRootGenerator p k U.frobenius U.cyclic (prime_to_p U.cyclic.pos) (unramifiedGenerator U)

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
