import Langlands.Geometry.LambdaAdicConstantFrobeniusLevel
import Langlands.Geometry.LambdaAdicConstantFrobeniusPolynomial
import Langlands.Geometry.LambdaAdicWeilSheafFibreIndependence
import Langlands.Geometry.SmoothLisseWeilSheafPurity
import WeilConjectures.SixFunctors.ProEtale.Adic.FiniteAdicHFinite

/-! # Purity for constant coefficients from purity of lisse Weil sheaves

`constantSystemPurity_of_smoothLisseWeilSheafPurity` deduces `ConstantSystemPurityStatement`
(Deligne, *La conjecture de Weil. II*, Corollaire 3.3.9) from
`SmoothLisseWeilSheafPurityStatement`, and `constantSystemPurity` proves
`ConstantSystemPurityStatement` by combining it with `smoothLisseWeilSheafPurity`.
-/

noncomputable section

universe u wX wR

open CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Geometry.EtaleSmoothProperPurity

set_option autoImplicit false

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.ProEtale Polynomial
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage
open EtaleFrobeniusCorrespondenceLefschetz Langlands.Cohomology.Weights
open Langlands.Geometry.EtaleConstantFrobeniusComparison
open Langlands.Geometry.LambdaAdicConstantFrobeniusLevel
open Langlands.Geometry.LambdaAdicConstantFrobeniusPolynomial
open Langlands.Geometry.LambdaAdicTorsionBound Langlands.Geometry.LambdaAdicWeilSheaf
open Langlands.Geometry.LambdaAdicWeilSheafFibreIndependence

/-- **Purity for constant coefficients** (Deligne, *La conjecture de Weil. II*,
Corollaire 3.3.9), assuming purity of lisse Weil sheaves on smooth proper schemes. -/
theorem constantSystemPurity_of_smoothLisseWeilSheafPurity
    (hg : SmoothLisseWeilSheafPurityStatement.{u}) : ConstantSystemPurityStatement.{u, wX, wR} := by
  intro k _ _ Ω _ _ _ X₀ X f₀ _ _ pr s hpb 𝒪 _ _ _ _ _ _ K _ _ _ hchar _ _ L _ hL j hj Fj hFj
    hFjs S φ ι i z hz
  classical
  -- the prime `ℓ`, the residue characteristic of `𝒪`
  obtain ⟨l, hl⟩ : ∃ l, ringChar (IsLocalRing.ResidueField 𝒪) = l := ⟨_, rfl⟩
  have : CharP (IsLocalRing.ResidueField 𝒪) l := hl ▸ ringChar.charP _
  have : Fact l.Prime := ⟨CharP.char_is_prime (IsLocalRing.ResidueField 𝒪) l⟩
  have : Fact (ringChar k ≠ l) := ⟨hl ▸ Ne.symm hchar⟩
  have hlm : (l : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪 := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact CharP.cast_eq_zero _ l
  -- an integer polynomial with Weil-number roots killing `γ^{*j}` on `Hⁱ(X̄, ℚ̄_ℓ)`
  let : X₀.Over (Spec (.of k)) := ⟨f₀⟩
  have : IsProper (X₀ ↘ Spec (.of k)) := ‹IsProper f₀›
  have : Smooth (X₀ ↘ Spec (.of k)) := ‹Smooth f₀›
  obtain ⟨Q, hQ, hQW⟩ :=
    exists_intPolynomial_aeval_adicConstantHPullback_eq_zero (k₀ := k) (l := l) X₀ hg i j hj
  -- the geometric fibre `X̄`
  let a := f₀.geometricFiberToAlgebraicClosure
  have hpb' : IsPullback f₀.geometricFiberProj a f₀ (Spec.algebraMap k (AlgebraicClosure k)) :=
    IsPullback.of_hasPullback _ _
  have : IsProper a := MorphismProperty.of_isPullback (P := @IsProper) hpb' ‹_›
  have : CompactSpace f₀.geometricFiber := QuasiCompact.compactSpace_of_compactSpace a
  have : QuasiSeparatedSpace f₀.geometricFiber := quasiSeparatedSpace_of_quasiSeparated a
  have hl' : ((l : ℕ) : AlgebraicClosure k) ≠ 0 := by
    intro h0
    have h1 : ((l : ℕ) : k) = 0 :=
      (algebraMap k (AlgebraicClosure k)).injective (by simpa using h0)
    exact (Fact.out : ringChar k ≠ l)
      ((Nat.Prime.eq_one_or_self_of_dvd (Fact.out : l.Prime) _
        (ringChar.dvd h1)).resolve_left CharP.ringChar_ne_one)
  have hfin : ∀ m q, Finite (FiniteAdicH f₀.geometricFiber l m q) :=
    fun m q => finite_finiteAdicH l a hl' m q
  let : HasDerivedCategory (ModuleSheaf f₀.geometricFiber 𝒪) := HasDerivedCategory.standard _
  -- `ℓ^c · Q(T_n) = 0` on every level of `X̄`, hence `Q(T) = 0` on `K ⊗ lim_n Hⁱ(X̄, S'_n)`
  obtain ⟨c, hc⟩ := exists_pow_smul_aeval_frobeniusOperator_app_eq_zero f₀ L hlm hfin hL i j hj Q hQ
  have hc0 : ((l ^ c : ℕ) : K) ≠ 0 := by
    rw [← map_natCast (algebraMap 𝒪 K)]
    exact (map_ne_zero_iff _ (IsFractionRing.injective 𝒪 K)).2
      (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : l.Prime).ne_zero))
  have hQbar := aeval_baseChange_limMap_eq_zero (K := K) _ hc0 Q hc
  -- transfer to `X` along the conjugation of `geometricFibreIndependence`
  obtain ⟨e, he⟩ := (geometricFibreIndependence k Ω (AlgebraicClosure k) X₀ X f₀.geometricFiber
    f₀ pr s f₀.geometricFiberProj a hpb hpb' 𝒪 K L j hj Fj hFj hFjs (fibreFrobeniusPow f₀ j)
    (fibreFrobeniusPow_comp_geometricFiberProj f₀ j)
    (fibreFrobeniusPow_comp_geometricFiberToAlgebraicClosure f₀ j)).1 i
  have hQX : aeval ((limMap (frobeniusOperator (S := S) i φ)).hom.baseChange K) Q = 0 := by
    have he' : ∀ y, e ((limMap (frobeniusOperator (S := S) i φ)).hom.baseChange K y) =
        (limMap (frobeniusOperator (S := L ⋙ inverseImage f₀.geometricFiberProj 𝒪) i
          (fibreFrobeniusCoefficient f₀ L j))).hom.baseChange K (e y) :=
      fun y => LinearMap.congr_fun he y
    refine LinearMap.ext fun y => e.injective ?_
    rw [map_aeval_apply e he' Q y, hQbar, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]
  exact hQW z (aeval_eq_zero_of_hasEigenvalue_baseChange hQX ι hz)

/-- **Purity for constant coefficients** (Deligne, *La conjecture de Weil. II*,
Corollaire 3.3.9): for a smooth proper scheme over a finite field, every eigenvalue of the
geometric Frobenius on the λ-adic cohomology with constant coefficients in degree `i` is a
Weil number of weight `i`. -/
theorem constantSystemPurity : ConstantSystemPurityStatement.{u, wX, wR} :=
  constantSystemPurity_of_smoothLisseWeilSheafPurity smoothLisseWeilSheafPurity

end Langlands.Geometry.EtaleSmoothProperPurity
