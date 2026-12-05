import Langlands.TraceFormula.CyclicFieldGlobalizationStatement
import Langlands.BaseChange.CyclicNormDeterminant
import Langlands.Global.AdelicFunctoriality.UniquePlaceCompletion
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Units.Equiv

/-! # Changing the generator in a cyclic field globalization -/

noncomputable section

open scoped TensorProduct

namespace Langlands.TraceFormula

variable {K L A : Type*} [Field K] [Field L] [Algebra K L]
  [CommRing A] [Algebra K A]

open Fin.CommRing in
/-- Multiplying the split coordinate indices by a unit modulo `l` carries the
action of the corresponding power of `σ` to the one-step shift. -/
theorem IsCyclicShiftSplit.of_coprime_pow {σ : L ≃ₐ[K] L} {l r : ℕ}
    (hs : IsCyclicShiftSplit K L A σ l) (hl : 0 < l) (hr : r.Coprime l) :
    IsCyclicShiftSplit K L A (σ ^ r) l := by
  let : NeZero l := ⟨hl.ne'⟩
  obtain ⟨e, he⟩ := hs
  let action (τ : L ≃ₐ[K] L) : A ⊗[K] L ≃ₐ[A] A ⊗[K] L :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) τ
  have hmul (τ η : L ≃ₐ[K] L) :
      action (τ * η) = (action η).trans (action τ) :=
    Algebra.TensorProduct.congr_trans (AlgEquiv.refl : A ≃ₐ[A] A)
      (AlgEquiv.refl : A ≃ₐ[A] A) η τ
  have hpow (k : ℕ) (y : A ⊗[K] L) (i : Fin l) :
      e (action (σ ^ k) y) i = e y (i + (k : Fin l)) := by
    induction k generalizing y i with
    | zero =>
      rw [pow_zero]
      change e (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A)
        (AlgEquiv.refl : L ≃ₐ[K] L) y) i = _
      simp only [Algebra.TensorProduct.congr_refl, AlgEquiv.coe_refl, id_eq,
        Nat.cast_zero, add_zero]
    | succ k ih =>
      rw [pow_succ', hmul, AlgEquiv.trans_apply, congrFun (he _) i,
        ih, finRotate_apply, Nat.cast_succ, add_right_comm, add_assoc]
  let coord := ZMod.finEquiv l
  let multiplier := ZMod.unitOfCoprime r hr
  let reindex := coord.toEquiv.trans (multiplier.mulLeft.trans coord.symm.toEquiv)
  have hreindex (i : Fin l) : coord (reindex i) = (multiplier : ZMod l) * coord i := by
    change coord (coord.symm ((multiplier : ZMod l) * coord i)) = _
    exact coord.apply_symm_apply _
  refine ⟨e.trans (AlgEquiv.piCongrLeft' A (fun _ : Fin l => A) reindex.symm), fun y => ?_⟩
  funext i
  change e (action (σ ^ r) y) (reindex i) = e y (reindex (finRotate l i))
  rw [hpow]
  apply congrArg (e y)
  apply coord.injective
  rw [map_add, map_natCast, hreindex, hreindex, finRotate_apply, map_add, map_one,
    mul_add, mul_one, ZMod.coe_unitOfCoprime]

end Langlands.TraceFormula

namespace Langlands.BaseChange

open Global Global.AdelicFunctoriality

section Cyclic

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
  {σ τ : E ≃ₐ[F] E} {l : ℕ}

private theorem exists_coprime_pow_eq (hσ : IsCyclicAlgebra σ l) (hτ : IsCyclicAlgebra τ l) :
    ∃ r : ℕ, r.Coprime l ∧ σ ^ r = τ := by
  let : FiniteDimensional F E := hσ.1
  let : IsGalois F E := hσ.isGalois
  have hgen : Subgroup.zpowers σ = ⊤ := by
    apply (Subgroup.card_eq_iff_eq_top _).mp
    rw [Nat.card_zpowers, hσ.2.2.2.1, IsGalois.card_aut_eq_finrank, hσ.2.1]
  have hmem : τ ∈ Subgroup.zpowers σ := hgen.symm ▸ Subgroup.mem_top τ
  obtain ⟨r, hr⟩ := (mem_powers_iff_mem_zpowers.mpr hmem : τ ∈ Submonoid.powers σ)
  have horder := hτ.2.2.2.1
  rw [← hr, orderOf_pow, hσ.2.2.2.1, Nat.div_eq_self] at horder
  exact ⟨r, Nat.coprime_iff_gcd_eq_one.mpr
    ((Nat.gcd_comm r l).trans (horder.resolve_left hσ.pos.ne')), hr⟩

private theorem isCyclicAlgebra_coprime_pow (hσ : IsCyclicAlgebra σ l) {r : ℕ}
    (hr : r.Coprime l) : IsCyclicAlgebra (σ ^ r) l := by
  have hr' : r.Coprime (orderOf σ) := hσ.2.2.2.1.symm ▸ hr
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hr'
  refine ⟨hσ.1, hσ.2.1, hσ.2.2.1, hr'.symm.orderOf_pow.trans hσ.2.2.2.1, fun x hx => ?_⟩
  have hfix (j : ℕ) : ((σ ^ r) ^ j) x = x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hx]
  apply hσ.2.2.2.2
  rw [← hk]
  exact hfix k

end Cyclic

open scoped FiniteExtension in
/-- The same global fields and comparison at the distinguished place work for
both local generators. The second global automorphism is a coprime power of the
first, so the split-place charts can be changed by `IsCyclicShiftSplit.of_coprime_pow`. -/
theorem exists_generatorChange_at_uniquePlace
    {F E K L : Type*} [Field F] [Field E] [Algebra F E]
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {p : FinitePlace K} (w : FinitePlacesAbove L p) (hw : ∀ z : FinitePlacesAbove L p, z = w)
    (b : E ≃+* w.1.adicCompletion L)
    {σ τ : E ≃ₐ[F] E} {σ₀ : L ≃ₐ[K] L} {l : ℕ}
    (hσ : IsCyclicAlgebra σ l) (hτ : IsCyclicAlgebra τ l) (h₀ : IsCyclicAlgebra σ₀ l)
    (hb : ∀ x, b (σ x) = uniquePlaceCompletionAutEquiv w hw σ₀ (b x)) :
    ∃ r : ℕ, r.Coprime l ∧ IsCyclicAlgebra (σ₀ ^ r) l ∧
      ∀ x, b (τ x) = uniquePlaceCompletionAutEquiv w hw (σ₀ ^ r) (b x) := by
  have hequiv (k : ℕ) (x : E) :
      b ((σ ^ k) x) = uniquePlaceCompletionAutEquiv w hw (σ₀ ^ k) (b x) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hb, ih]
  obtain ⟨r, hr, rfl⟩ := exists_coprime_pow_eq hσ hτ
  exact ⟨r, hr, isCyclicAlgebra_coprime_pow h₀ hr, hequiv r⟩

end Langlands.BaseChange
