import Langlands.Geometry.EtaleSmoothProperPurityInputs
import Langlands.Geometry.PureEigenvalueWeilNumber
import Langlands.Geometry.LambdaAdicTorsionBound
import Langlands.Geometry.LambdaAdicEigenvalues
import WeilConjectures.WeilSheaf.CohomologyAdicConstantLattice
import WeilConjectures.WeilSheaf.Constant
import WeilConjectures.DeligneLaumon.Reduction.QuasiFiniteMixed

/-! # An integer polynomial with Weil-number roots killing Frobenius on `Hⁱ(Ȳ, ℚ̄_ℓ)`

For `Y` smooth and proper over a finite field `k₀`, purity of the constant Weil sheaf
(`SmoothLisseWeilSheafPurityStatement`) yields an integer polynomial `Q` whose complex roots are
Weil numbers of weight `i` for `|k₀|ʲ` and with `Q(γ^{*j}) = 0` on weil-conjectures' pro-étale
cohomology `Hⁱ(Ȳ, ℚ̄_ℓ)`, `γ` the geometric Galois Frobenius of the geometric fibre `Ȳ`
(`exists_intPolynomial_aeval_adicConstantHPullback_eq_zero`).
-/

universe u

namespace Langlands.Geometry.LambdaAdicConstantFrobeniusPolynomial

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.ProEtale Polynomial
open Langlands.Cohomology.Weights Langlands.Geometry.EtaleSmoothProperPurity
open Langlands.Geometry.LambdaAdicWeilSheaf Langlands.Geometry.LambdaAdicTorsionBound
open Langlands.Geometry.LambdaAdicEigenvalues

/-- **Roots of the minimal polynomial of a Weil number.** If `β ∈ ℚ̄_ℓ` is algebraic over `ℚ` and
`ι₀ β` is a Weil number of weight `w` for `q` for some embedding `ι₀ : ℚ̄_ℓ → ℂ`, every complex
root of the minimal polynomial of `β` over `ℚ` is a Weil number of weight `w` for `q`. -/
theorem isWeilNumber_of_aeval_minpoly_eq_zero {q : ℕ} {w : ℤ} {ℓ : ℕ} [Fact ℓ.Prime]
    {β : PadicAlgCl ℓ} (hβ : IsAlgebraic ℚ β) (ι₀ : PadicAlgCl ℓ →+* ℂ)
    (hW : IsWeilNumber q w (ι₀ β)) {z : ℂ} (hz : aeval z (minpoly ℚ β) = 0) :
    IsWeilNumber q w z := by
  have hint : IsIntegral ℚ β := hβ.isIntegral
  have hmin : minpoly ℚ (ι₀ β) = minpoly ℚ β :=
    minpoly.algHom_eq ι₀.toRatAlgHom ι₀.injective β
  have hz' : minpoly ℚ β = minpoly ℚ z :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hz (minpoly.monic hint)
  refine ⟨⟨minpoly ℚ β, minpoly.ne_zero hint, hz⟩, fun z' hz'' => hW.2 z' ?_⟩
  rw [hmin, hz']
  exact hz''

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  (Y : Scheme.{u}) [Y.Over (Spec (.of k₀))] [IsProper (Y ↘ Spec (.of k₀))]
  [Smooth (Y ↘ Spec (.of k₀))]

/-- **An annihilating integer polynomial with Weil-number roots.** Let `Y` be smooth and proper
over the finite field `k₀`, `ℓ ≠ char k₀`, `i` a degree and `j > 0`. Assuming purity of lisse
Weil sheaves on smooth proper schemes, there is `Q ∈ ℤ[X]` such that `Q(γ^{*j}) = 0` on
`Hⁱ(Ȳ, ℚ̄_ℓ)` (in the form `(Q ∘ Xʲ)(γ^*) = 0`) and every complex root of `Q` is a Weil number of
weight `i` for `|k₀|ʲ`. -/
theorem exists_intPolynomial_aeval_adicConstantHPullback_eq_zero
    (hg : SmoothLisseWeilSheafPurityStatement.{u}) (i j : ℕ) (hj : 0 < j) :
    ∃ Q : ℤ[X], aeval (adicConstantHPullback l
        (Y ↘ Spec (.of k₀)).geometricGaloisFrobenius.asIso i) (Q.comp (X ^ j)) = 0 ∧
      ∀ z : ℂ, aeval z Q = 0 → IsWeilNumber (Nat.card k₀ ^ j) i z := by
  classical
  obtain ⟨Θ, hΘ⟩ :=
    WeilSheaf.exists_linearEquiv_adicConstantH_cohomology_adicConstantHPullback (k₀ := k₀)
      (l := l) (Y := Y) i
  set F : Module.End (PadicAlgCl l) ((WeilSheaf.adicConstant k₀ l Y).cohomology (i : ℤ)).carrier :=
    ((WeilSheaf.adicConstant k₀ l Y).cohomology (i : ℤ)).frobeniusEnd
  have hq : 1 < Nat.card k₀ := Finite.one_lt_card
  -- eigenvalues of `F` are pure of weight `i` for every embedding
  have hpure : ∀ α, F.HasEigenvalue α → ∀ ι : PadicAlgCl l →+* ℂ,
      ‖ι α‖ = (Nat.card k₀ : ℝ) ^ (((i : ℤ) : ℝ) / 2) := by
    intro α hα ι
    have h := hg k₀ l Y (WeilSheaf.adicConstant k₀ l Y) (WeilSheaf.isLisse_adicConstant k₀ l Y) ι 0
      WeilSheaf.isPunctuallyPureOfWeight_adicConstant (i : ℤ) α hα
    simpa using h
  -- the characteristic polynomial of `Fʲ` and its roots
  set χ := (F ^ j).charpoly
  have hroot : ∀ β ∈ χ.roots, IsAlgebraic ℚ β ∧
      ∀ ι : PadicAlgCl l →+* ℂ, IsWeilNumber (Nat.card k₀ ^ j) i (ι β) := by
    intro β hβ
    have hβ' : (F ^ j).HasEigenvalue β :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (isRoot_of_mem_roots hβ)
    obtain ⟨α, hα, rfl⟩ := exists_hasEigenvalue_pow_eq F hj hβ'
    obtain ⟨halg, hW⟩ := pureEigenvalueWeilNumber l (Nat.card k₀) hq i α (hpure α hα)
    exact ⟨(halg.isIntegral.pow j).isAlgebraic, fun ι => hW j ι⟩
  set Qℚ : ℚ[X] := (χ.roots.map fun β => minpoly ℚ β).prod with hQℚ
  obtain ⟨b, hb, hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) Qℚ
  set Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) Qℚ
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  refine ⟨Q, ?_, fun z hz => ?_⟩
  · -- `χ` divides the image of `Q`, so `Q(Fʲ) = 0` by Cayley–Hamilton
    have hχ : (χ.roots.map fun a => X - C a).prod = χ :=
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq (LinearMap.charpoly_monic _)
        IsAlgClosed.card_roots_eq_natDegree
    have hdvd : χ ∣ Qℚ.map (algebraMap ℚ (PadicAlgCl l)) := by
      rw [← hχ, Polynomial.map_multiset_prod, Multiset.map_map]
      refine Multiset.prod_dvd_prod_of_dvd _ _ fun β _ => dvd_iff_isRoot.2 ?_
      rw [Function.comp_apply, IsRoot.def, eval_map_algebraMap, minpoly.aeval]
    have hmapQ : Q.map (algebraMap ℤ (PadicAlgCl l)) =
        b • Qℚ.map (algebraMap ℚ (PadicAlgCl l)) := by
      rw [IsScalarTower.algebraMap_eq ℤ ℚ (PadicAlgCl l), ← Polynomial.map_map, hQ]
      exact map_zsmul (Polynomial.mapRingHom (algebraMap ℚ (PadicAlgCl l))) b Qℚ
    have hFQ : aeval (F ^ j) Q = 0 := by
      rw [← aeval_map_algebraMap (PadicAlgCl l), hmapQ]
      exact aeval_eq_zero_of_dvd_aeval_eq_zero (dvd_smul_of_dvd b hdvd)
        (LinearMap.aeval_self_charpoly _)
    ext y
    apply Θ.injective
    rw [LinearMap.zero_apply, map_zero,
      map_aeval_apply Θ (b := F) (fun y => hΘ y), aeval_comp, aeval_X_pow, hFQ,
      LinearMap.zero_apply]
  · -- a complex root of `Q` is a root of some `minpoly ℚ β`
    have hzQ : aeval z Qℚ = 0 := by
      have h1 : aeval z (Q.map (algebraMap ℤ ℚ)) = 0 := by
        rw [aeval_map_algebraMap]
        exact hz
      rw [hQ, map_zsmul] at h1
      exact (smul_eq_zero.1 h1).resolve_left hb0
    rw [hQℚ, map_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff,
      Multiset.mem_map] at hzQ
    obtain ⟨β, hβ, hβz⟩ := hzQ
    obtain ⟨ι₀⟩ := PadicAlgCl.nonempty_ringHom_complex l
    exact isWeilNumber_of_aeval_minpoly_eq_zero (hroot β hβ).1 ι₀ ((hroot β hβ).2 ι₀) hβz

end Langlands.Geometry.LambdaAdicConstantFrobeniusPolynomial
