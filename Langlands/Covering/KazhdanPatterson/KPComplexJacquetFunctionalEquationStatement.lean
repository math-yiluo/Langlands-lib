import Langlands.Representation.Archimedean.StandardModule
import Langlands.LocalFactor.ArchimedeanScaling
import Langlands.Analysis.Meromorphic.AnalyticSystems
import Langlands.Group.GL.InversionUnipotentHaar

/-!
# The functional equation of the Jacquet integral over `ℂ` (Kazhdan–Patterson Theorem I.6.6)

Over `F = ℂ` the cover of Kazhdan and Patterson splits and the genuine principal series are the
smooth principal series of `GL_r(ℂ)` (§I.6, printed p. 101). This module states Theorem I.6.6 of
Kazhdan and Patterson (printed p. 105) for them, together with the convergence assertions of
Proposition I.6.1 (printed p. 102) that it uses.

Every continuous character of `ℂˣ` is `z ↦ (z/|z|)^k |z|_ℂ^s` with `k ∈ ℤ`, `s ∈ ℂ`; the principal
series is parametrized by `k ∈ ℤ^r` and `s ∈ ℂ^r`, and `s` is the complex parameter of the flat
families. Measures on unipotent subgroups are the products of `|dz ∧ dz̄|` (twice Lebesgue measure)
in the matrix entries, and the additive character is `e(z) = exp(2πi(z + z̄))`, as in the source.

It defines

* `kpComplexCharacter k s z = (z/|z|)^k |z|_ℂ^s` and the family `kpComplexCharacterFamily k s`;
* `kpComplexCoordinateMeasure ι`, the product of the standard complex additive measures;
* `kpComplexIntertwiningIntegral σ f g = ∫_{N*(w)} f(w⁻¹ n g) dn` for the permutation matrix `w`
  of `σ`, over the unipotent matrices supported on the positions `(i, j)`, `i < j`,
  `σ⁻¹ j < σ⁻¹ i`, and its region of absolute convergence `kpComplexIntertwiningRegion σ`;
* `kpComplexCoordinateJacquetIntegral f = ∫_N ē(∑ᵢ n_{i,i+1}) f(w₀⁻¹ n) dn`, in the coordinates
  of `N` with the measure above, and the dominant region;
* `IsKPComplexFlatFamily k F`: `F s` lies in the principal series of `(k, s)` for every `s`,
  with a restriction to `U(r)` independent of `s`;
* `IsKPComplexJacquetContinuation k Λ`: `Λ s` is a linear form for every `s`, and for every flat
  family `F` there is an open dense set `U` on which `s ↦ Λ s (F s)` is holomorphic, such that the
  function is meromorphic on `ℂ^r` with domain of holomorphy `U` and equals the Jacquet integral at
  the dominant points of `U` (its values off `U` are not constrained);
* `kpComplexLFactor`, `kpComplexEpsilonFactor` and `kpComplexJacquetFactor`, the factor of the
  functional equation;
* `KPComplexJacquetFunctionalEquationStatement`, the assertion.

The statement is not proved here.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate Manifold

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean
open Langlands.GeneralLinear (InversionRoot inversionCoordinates)
open Langlands.LocalFactor.Archimedean (complexStandardMeasure complexTateEpsilon)

/-- The character `z ↦ (z/|z|)^k |z|_ℂ^s` of `ℂˣ`, with `|z|_ℂ = z z̄ = |z|²`. Every continuous
character of `ℂˣ` has this form. -/
def kpComplexCharacter (k : ℤ) (s : ℂ) (z : ℂˣ) : ℂ :=
  ((z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ)) ^ k * (((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s)

/-- The family of characters `χᵢ = kpComplexCharacter (k i) (s i)`, `i < r`, indexed by `ℕ` as
`principalSeries` requires (the value at `i ≥ r` is not used). -/
def kpComplexCharacterFamily {r : ℕ} (k : Fin r → ℤ) (s : Fin r → ℂ) : ℕ → ℂˣ → ℂ :=
  fun i z => if h : i < r then kpComplexCharacter (k ⟨i, h⟩) (s ⟨i, h⟩) z else 1

/-- The product over the coordinates `ι` of the measure `|dz ∧ dz̄|`, twice Lebesgue measure, on
`ℂ` (Kazhdan–Patterson, Remark after Lemma I.6.2, printed p. 102). -/
def kpComplexCoordinateMeasure (ι : Type) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.pi fun _ : ι => complexStandardMeasure.measure

/-- The intertwining integral `(I_w f)(g) = ∫_{N*(w)} f(w⁻¹ n g) dn` (§I.6, printed p. 101), for
the permutation matrix `w` of `σ`. -/
def kpComplexIntertwiningIntegral {r : ℕ} (σ : Equiv.Perm (Fin r))
    (f : Langlands.GeneralLinear r ℂ → ℂ) (g : Langlands.GeneralLinear r ℂ) : ℂ :=
  ∫ x, f ((GeneralLinear.permutation r ℂ σ)⁻¹ *
      ((inversionCoordinates (F := ℂ) σ).symm x).val * g)
    ∂kpComplexCoordinateMeasure (InversionRoot σ)

/-- The parameters `s` with `Re(sᵢ - sⱼ) > 0` for the positive roots `α = (i, j)` with
`wα < 0`, that is `i < j` and `σ j < σ i`: the region of Proposition I.6.1 (printed p. 102). -/
def kpComplexIntertwiningRegion {r : ℕ} (σ : Equiv.Perm (Fin r)) : Set (Fin r → ℂ) :=
  {s | ∀ i j : Fin r, i < j → σ j < σ i → 0 < (s i - s j).re}

/-- The dominant parameters: `Re(sᵢ - sⱼ) > 0` for all `i < j`. -/
def kpComplexDominantRegion (r : ℕ) : Set (Fin r → ℂ) :=
  {s | ∀ i j : Fin r, i < j → 0 < (s i - s j).re}

/-- The integrand `n ↦ ē(∑ᵢ n_{i,i+1}) f(w₀⁻¹ n)` of the Jacquet integral, in the coordinates of
`N = N*(w₀)`, with `e = complexStandardCharacter`, `e(z) = exp(2πi(z + z̄))`. -/
def kpComplexCoordinateJacquetIntegrand {r : ℕ} (f : Langlands.GeneralLinear r ℂ → ℂ)
    (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) : ℂ :=
  conj ((Langlands.LocalFactor.Archimedean.complexStandardCharacter
      (∑ p : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)),
        if (p.1.2 : ℕ) = p.1.1 + 1 then x p else 0) : Circle) : ℂ) *
    f ((GeneralLinear.permutation r ℂ Fin.revPerm)⁻¹ *
      ((inversionCoordinates (F := ℂ) Fin.revPerm).symm x).val)

/-- The Jacquet integral `⟨λ_I, f⟩ = ∫_N ē(n) f(w₀⁻¹ n) dn` (§I.6, printed pp. 104–105), in the
coordinates of `N` with the product of the measures `|dz ∧ dz̄|`. -/
def kpComplexCoordinateJacquetIntegral {r : ℕ} (f : Langlands.GeneralLinear r ℂ → ℂ) : ℂ :=
  ∫ x, kpComplexCoordinateJacquetIntegrand f x
    ∂kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)))

/-- A flat family: `F s` lies in the principal series of `(k, s)` for every `s ∈ ℂ^r`, and the
restriction of `F s` to `U(r)` does not depend on `s` (the sections `f_t` of §I.2, used in §I.6). -/
def IsKPComplexFlatFamily {r : ℕ} (k : Fin r → ℤ)
    (F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ) : Prop :=
  (∀ s, F s ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)) ∧
    ∀ s s' (κ : Langlands.GeneralLinear r ℂ), κ ∈ unitaryCompact ℂ r → F s κ = F s' κ

/-- `Λ` is a meromorphic continuation of the Jacquet integral in the flat families for `k`: for
every flat family `F`, the function `s ↦ Λ s (F s)` is meromorphic on `ℂ^r` (in the sense of
`IsMeromorphicOn`, with a domain of holomorphy `U`), and on `U` it is the Jacquet integral at the
dominant parameters. -/
def IsKPComplexJacquetContinuation {r : ℕ} (k : Fin r → ℤ)
    (Λ : (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ, IsKPComplexFlatFamily k F →
    ∃ U : Set (Fin r → ℂ),
      Langlands.Analysis.Meromorphic.IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun s => Λ s (F s)) U ∧
        ∀ s ∈ U, s ∈ kpComplexDominantRegion r →
          Λ s (F s) = kpComplexCoordinateJacquetIntegral (F s)

/-- Kazhdan and Patterson's `L(χ)` over `ℂ` (printed p. 101) for `χ = (z/|z|)^d |z|_ℂ^a`: writing
`χ(z) = |z|_ℂ^t z^{-m}` or `|z|_ℂ^t z̄^{-m}` with `m = |d|`, `t = a + |d|/2`, it is
`(2π)^{1-t} Γ(t)`. -/
def kpComplexLFactor (d : ℤ) (a : ℂ) : ℂ :=
  (Real.pi : ℂ) * Complex.Gammaℂ (a + (d.natAbs : ℂ) / 2)

/-- Kazhdan and Patterson's `ε(χ) = i^{-m}` (printed p. 105) for `χ = (z/|z|)^d |z|_ℂ^a`,
`m = |d|`. -/
def kpComplexEpsilonFactor (d : ℤ) : ℂ :=
  (complexTateEpsilon d.natAbs)⁻¹

/-- The factor `∏_{α > 0, wα < 0} ω(η_α) ε(ω_α)⁻¹ L(ω_α) L(|·| ω_α⁻¹)⁻¹` of Theorem I.6.6, for
`ω = (χᵢ)` with `χᵢ = kpComplexCharacter (k i) (s i)` and `w` the permutation matrix of `σ`. For
`α = (i, j)`, `i < j`, `σ j < σ i`: `ω_α = χᵢ/χⱼ = (z/|z|)^{kᵢ-kⱼ} |z|_ℂ^{sᵢ-sⱼ}`,
`ω(η_α) = χᵢ(-1) = (-1)^{kᵢ}`, and `|·| ω_α⁻¹ = (z/|z|)^{kⱼ-kᵢ} |z|_ℂ^{1-(sᵢ-sⱼ)}`. -/
def kpComplexJacquetFactor {r : ℕ} (σ : Equiv.Perm (Fin r)) (k : Fin r → ℤ) (s : Fin r → ℂ) :
    ℂ :=
  ∏ p ∈ (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1),
    (-1 : ℂ) ^ (k p.1) * (kpComplexEpsilonFactor (k p.1 - k p.2))⁻¹ *
      kpComplexLFactor (k p.1 - k p.2) (s p.1 - s p.2) /
        kpComplexLFactor (k p.2 - k p.1) (1 - (s p.1 - s p.2))

/-- Theorem I.6.6 of Kazhdan and Patterson (printed p. 105), with the convergence assertions of
Proposition I.6.1 (printed p. 102), for the principal series of `GL_r(ℂ)`. For every `r`, every
`k ∈ ℤ^r` and every permutation `σ` with permutation matrix `w`:

1. for every flat family `F` and every dominant `s`, the Jacquet integrand of `F s` is
   integrable;
2. a meromorphic continuation `Λ` of the Jacquet integral in the flat families exists;
3. for every flat family `F` and every `s` in `kpComplexIntertwiningRegion σ`, the integral
   `I_w (F s)` converges absolutely at every `g` and lies in the principal series of
   `(k ∘ σ⁻¹, s ∘ σ⁻¹)`;
4. for all continuations `Λ` for `k` and `Λ'` for `k ∘ σ⁻¹` and every flat family `F` whose
   member at `0` is `U(r)`-finite, the identity
   `Λ'(s ∘ σ⁻¹)(I_w (F s)) = kpComplexJacquetFactor σ k s · Λ s (F s)` holds on a nonempty open
   subset of `kpComplexIntertwiningRegion σ`. -/
def KPComplexJacquetFunctionalEquationStatement : Prop :=
  ∀ (r : ℕ) (k : Fin r → ℤ),
    (∀ F, IsKPComplexFlatFamily k F → ∀ s ∈ kpComplexDominantRegion r,
      Integrable (kpComplexCoordinateJacquetIntegrand (F s))
        (kpComplexCoordinateMeasure
          (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r))))) ∧
    (∃ Λ, IsKPComplexJacquetContinuation k Λ) ∧
    ∀ σ : Equiv.Perm (Fin r),
      (∀ F, IsKPComplexFlatFamily k F → ∀ s ∈ kpComplexIntertwiningRegion σ,
        (∀ g : Langlands.GeneralLinear r ℂ,
          Integrable (fun x => F s ((GeneralLinear.permutation r ℂ σ)⁻¹ *
              ((inversionCoordinates (F := ℂ) σ).symm x).val * g))
            (kpComplexCoordinateMeasure (InversionRoot σ))) ∧
        kpComplexIntertwiningIntegral σ (F s) ∈
          principalSeries ℂ r (kpComplexCharacterFamily (k ∘ σ.symm) (s ∘ σ.symm))) ∧
      ∀ Λ Λ', IsKPComplexJacquetContinuation k Λ →
        IsKPComplexJacquetContinuation (k ∘ σ.symm) Λ' →
        ∀ F, IsKPComplexFlatFamily k F →
          F 0 ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k 0))
            (unitaryCompact ℂ r) →
          ∃ W : Set (Fin r → ℂ), IsOpen W ∧ W.Nonempty ∧ W ⊆ kpComplexIntertwiningRegion σ ∧
            ∀ s ∈ W, Λ' (s ∘ σ.symm) (kpComplexIntertwiningIntegral σ (F s)) =
              kpComplexJacquetFactor σ k s * Λ s (F s)

end Langlands.KazhdanPatterson
