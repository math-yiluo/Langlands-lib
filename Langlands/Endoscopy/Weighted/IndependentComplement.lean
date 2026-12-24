import Langlands.Endoscopy.Weighted.FirstVariation
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Relative primality and deletion of one coordinate -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

variable {ι k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- A family of coordinates which is algebraically independent after deleting at most one. -/
def IndependentComplement (k : Type*) [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω]
    (y : ι → Ω) : Prop :=
  AlgebraicIndependent k y ∨ ∃ i : ι, AlgebraicIndependent k (fun j : {j // j ≠ i} => y j)

namespace IndependentComplement

open scoped nonZeroDivisors
open Polynomial IsLocalization

private theorem coprime_fraction {R K : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    {f g : R[X]} (h : IsRelPrime f g) :
    IsCoprime (f.map (algebraMap R K)) (g.map (algebraMap R K)) := by
  apply IsRelPrime.isCoprime
  intro d hf hg
  have hn : d ≠ 0 := by
    have hi := Polynomial.map_injective _ (IsFractionRing.injective R K)
    rcases h.ne_zero_or_ne_zero with h | h
    · exact ne_zero_of_dvd_ne_zero (fun e => h (hi (e.trans (Polynomial.map_zero _).symm))) hf
    · exact ne_zero_of_dvd_ne_zero (fun e => h (hi (e.trans (Polynomial.map_zero _).symm))) hg
  let b := integerNormalization R⁰ d
  have hb : b.primPart.map (algebraMap R K) ∣ d := by
    obtain ⟨c, hc, he⟩ := integerNormalization_spec R⁰ d
    have hu : IsUnit (C (algebraMap R K c)) :=
      (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
        (nonZeroDivisors.ne_zero hc))).map C
    apply hu.dvd_mul_left.mp
    rw [Algebra.smul_def, algebraMap_apply] at he
    rw [← he]
    exact map_dvd (mapRingHom (algebraMap R K)) b.primPart_dvd
  apply isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R := R) hn
  exact h (b.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (hb.trans hf))
    (b.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (hb.trans hg))

private theorem no_common_zero {R : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    (φ : R[X] →+* Ω) (hi : Function.Injective (φ.comp C))
    {f g : R[X]} (h : IsRelPrime f g) (hf : φ f = 0) (hg : φ g = 0) : False := by
  let ψ := eval₂RingHom (IsFractionRing.lift (K := FractionRing R) hi) (φ X)
  have he : ψ.comp (mapRingHom (algebraMap R (FractionRing R))) = φ := by
    ext r
    · simp [ψ, IsFractionRing.lift_algebraMap]
    · simp [ψ]
  have hc := (coprime_fraction (K := FractionRing R) h).map ψ
  change IsCoprime ((ψ.comp (mapRingHom (algebraMap R (FractionRing R)))) f)
    ((ψ.comp (mapRingHom (algebraMap R (FractionRing R)))) g) at hc
  rw [he, hf, hg] at hc
  exact not_isRelPrime_zero_zero hc.isRelPrime

end IndependentComplement

namespace IndependentComplement

open MvPolynomial

theorem avoids {y : ι → Ω} (hy : IndependentComplement k y) {f g : MvPolynomial ι k}
    (h : IsRelPrime f g) (hf : aeval y f = 0) (hg : aeval y g = 0) : False := by
  classical
  rcases hy with hy | ⟨i, hi⟩
  · rw [hy.eq_zero_of_aeval_eq_zero f hf, hy.eq_zero_of_aeval_eq_zero g hg] at h
    exact not_isRelPrime_zero_zero h
  let R := MvPolynomial {j // j ≠ i} k
  let : NormalizedGCDMonoid R := Classical.arbitrary _
  let e := (renameEquiv k (Equiv.optionSubtypeNe i)).symm.trans (optionEquivLeft k _)
  let φ := (aeval y).comp e.symm.toAlgHom
  have hφ : φ.toRingHom.comp Polynomial.C =
      (aeval (R := k) (fun j : {j // j ≠ i} => y j)).toRingHom := by
    ext
    · simp [φ, e]
    · simp [φ, e]
  have hr : IsRelPrime (e f) (e g) := by
    apply IsRelPrime.of_map e.symm
    simpa using h
  apply no_common_zero (R := R) φ.toRingHom (hφ.symm ▸ hi) hr
  · simpa [φ] using hf
  · simpa [φ] using hg

theorem comp {y : ι → Ω} (hy : IndependentComplement k y) {σ : Type*}
    (u : σ → ι) (hu : Function.Injective u) : IndependentComplement k (y ∘ u) := by
  rcases hy with hy | ⟨i, hi⟩
  · exact .inl (hy.comp u hu)
  by_cases h : i ∈ Set.range u
  · obtain ⟨a, rfl⟩ := h
    refine .inr ⟨a, ?_⟩
    let v : {b // b ≠ a} → {j // j ≠ u a} := fun b => ⟨u b, fun e => b.2 (hu e)⟩
    exact hi.comp v fun _ _ e => Subtype.ext (hu (congrArg Subtype.val e))
  · let v : σ → {j // j ≠ i} := fun b => ⟨u b, fun e => h ⟨b, e⟩⟩
    exact .inl (hi.comp v fun _ _ e => hu (congrArg Subtype.val e))

/-- A value and a velocity with at most one coordinate to delete for
independence cannot give contact of order two with a squarefree equation. -/
theorem simple [Fintype ι] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {x v : ι → Ω} (hy : IndependentComplement k (Sum.elim v x))
    {f : MvPolynomial ι k} (h : Squarefree f) (hf : aeval x f = 0) :
    (∑ i, aeval x (pderiv i f) * v i) ≠ 0 := by
  let e := sumAlgEquiv k ι ι
  let y := Sum.elim v x
  have he : ((aeval y).toRingHom.comp e.symm.toRingHom).comp C =
      (aeval (R := k) x).toRingHom := by
    ext <;> simp [e, y]
  have hc (g : MvPolynomial ι k) : aeval y (e.symm (C g)) = aeval x g :=
    DFunLike.congr_fun he g
  intro hz
  apply hy.avoids (f := e.symm (C f)) (g := e.symm (firstVariation f))
  · apply IsRelPrime.of_map e
    simpa only [AlgEquiv.apply_symm_apply] using FirstVariation.isRelPrime p h
  · exact (hc f).trans hf
  · change aeval y (e.symm _) = 0
    simp only [firstVariation, map_sum, map_mul, hc]
    simpa [e, y] using hz

end IndependentComplement
end Langlands.Endoscopy.Weighted
