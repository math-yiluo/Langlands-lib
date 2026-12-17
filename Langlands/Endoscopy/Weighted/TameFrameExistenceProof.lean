import Langlands.Endoscopy.Weighted.FieldComparison
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-! # Existence of residue coordinates and compatible tame roots -/

namespace Langlands.Endoscopy.Weighted

open LocalGalois.Separable Henniart.Laumon Filter Polynomial

universe u v

/-- Project roots at products of finitely many indices to each divisor. A single
ultrafilter selects values in the finite sets of roots at all levels. -/
private theorem compatible_tame_roots {p : ℕ} (hp : p.Prime) {K : Type*} [Field K]
    (x : K) (hex : ∀ e : TameIndex p, ∃ y : K, y ^ e.val = x) :
    ∃ r : TameIndex p → K, (∀ e, r e ^ e.val = x) ∧
      ∀ e m : TameIndex p, e.val ∣ m.val → r m ^ (m.val / e.val) = r e := by
  classical
  let d (s : Finset (TameIndex p)) : TameIndex p :=
    ⟨∏ e ∈ s, e.val, Finset.prod_pos (fun e _ => e.property.1),
      hp.prime.not_dvd_finsetProd (fun e _ => e.property.2)⟩
  choose y hy using fun s => hex (d s)
  let U : Ultrafilter (Finset (TameIndex p)) := Ultrafilter.of atTop
  have hd (e : TameIndex p) : ∀ᶠ s in U, e.val ∣ (d s).val := by
    filter_upwards [(eventually_finset_mem_atTop e).filter_mono (Ultrafilter.of_le atTop)]
      with s hs using Finset.dvd_prod_of_mem Subtype.val hs
  have stable (e : TameIndex p) :
      ∃ z : K, z ^ e.val = x ∧ ∀ᶠ s in U, y s ^ ((d s).val / e.val) = z := by
    have hfin : {z : K | z ^ e.val = x}.Finite := by
      rw [← nthRootsFinset_toSet e.property.1]
      exact Finset.finite_toSet _
    refine (Ultrafilter.eventually_exists_mem_iff (f := U)
      (P := fun z s => y s ^ ((d s).val / e.val) = z) hfin).mp ?_
    filter_upwards [hd e] with s hs
    refine ⟨_, ?_, rfl⟩
    rw [← pow_mul, Nat.div_mul_cancel hs, hy]
  choose r hr hstable using stable
  refine ⟨r, hr, fun e m hem => ?_⟩
  obtain ⟨s, hm, he, hs⟩ := ((hstable m).and ((hstable e).and (hd m))).exists
  rw [← hm, ← he, ← pow_mul, ← Nat.mul_div_assoc _ hem, Nat.div_mul_cancel hs]

/-- Every tame exponent is nonzero in the separable closure, since its image
under reduction of integers is nonzero in the given residue coordinates. -/
private theorem tame_exponent_ne_zero {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (A : FieldFrame k F) (e : TameIndex (ringChar k)) :
    (e.val : SeparableClosure F) ≠ 0 := by
  intro h
  have hF : (e.val : F) = 0 := by
    apply (algebraMap F (SeparableClosure F)).injective
    rw [map_natCast, map_zero, h]
  have hO : (e.val : FML.ringOfIntegers F) = 0 := by
    apply (FML.ringOfIntegers F).subtype_injective
    rw [map_natCast, map_zero, hF]
  apply e.property.2
  apply (ringChar.spec k e.val).mp
  rw [← map_natCast A.residue, ← map_natCast (IsLocalRing.residue (FML.ringOfIntegers F)),
    hO, map_zero, map_zero]

/-- Extend the given coordinates on a field to an algebraic closure with
specified structure map. -/
private theorem extend_residue_equiv {K L k : Type*} [Field K] [Field L] [Field k]
    (f : K →+* L) (hf : letI := f.toAlgebra; IsAlgClosure K L) (a : K ≃+* k) :
    ∃ b : L ≃+* AlgebraicClosure k, ∀ x, b (f x) = algebraMap k (AlgebraicClosure k) (a x) := by
  let := f.toAlgebra
  have : IsAlgClosure K L := hf
  exact ⟨IsAlgClosure.equivOfEquiv L (AlgebraicClosure k) a,
    IsAlgClosure.equivOfEquiv_algebraMap L (AlgebraicClosure k) a⟩

/-- Every prescribed residue identification and uniformizer extend to a tame frame. -/
theorem tameFrameExistence : TameFrameExistenceStatement.{u, v} := by
  intro k _ _ F _ _ _ _ A
  obtain ⟨r, hr, hc⟩ := compatible_tame_roots (CharP.char_is_prime k (ringChar k))
      (algebraMap F (SeparableClosure F) A.uniformizer) (fun e => by
        let : NeZero (e.val : SeparableClosure F) := ⟨tame_exponent_ne_zero A e⟩
        exact IsSepClosed.exists_pow_nat_eq _ e.val)
  obtain ⟨b, hb⟩ := extend_residue_equiv (residueToFixedField F)
    (fixedFieldResidueIsAlgClosure F) A.residue
  exact ⟨⟨b, hb, r, hr, hc⟩⟩

end Langlands.Endoscopy.Weighted
