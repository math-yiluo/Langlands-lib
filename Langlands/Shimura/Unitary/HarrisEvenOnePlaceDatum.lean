import Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatumStatement
import Langlands.Shimura.Unitary.HarrisCMCompositeSplitCenterProof
import Langlands.Shimura.Unitary.HarrisReflexAtEmbeddingProof
import Langlands.Shimura.Unitary.ClozelOnePlaceExistence
import Langlands.Shimura.Unitary.QuasiSplitIsSplitAt

/-! # The one-place division datum over an even-degree totally real field

Proof of `HarrisEvenOnePlaceDatumStatement`. The split centre at the place `v₀` of `E₀`
below `v`, the inequality `v ≠ v̄` and the two places above `v₀` come from
`harrisCMCompositeSplitCenter`; Clozel's one-place existence theorem
`clozelOnePlaceExistence` at `n = r + 1` and `v₀` gives the division algebra with
involution, Harris's signature, division above `v₀` and the maximal-Witt model at the
other finite places; `harrisReflexAtEmbedding` at a complex embedding above the
distinguished real place gives the charts and the reflex field; and
`quasiSplitIsSplitAt` gives the matrix algebras at the places of `E` not above `v₀`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.FiniteUnitary

open NumberField _root_.Algebra Langlands.Global
open Langlands.GaloisRepresentation (residueCharacteristic)
open scoped NumberField

/-- A complex embedding of an algebraic extension above a real embedding of the base. -/
theorem exists_complexEmbedding_comp_eq_ofReal {F L : Type*} [Field F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] (τ : F →+* ℝ) :
    ∃ e : L →+* ℂ, e.comp (algebraMap F L) = Complex.ofRealHom.comp τ := by
  let _ : Algebra F ℂ := (Complex.ofRealHom.comp τ).toAlgebra
  exact ⟨(IsAlgClosed.lift : L →ₐ[F] ℂ).toRingHom, (IsAlgClosed.lift : L →ₐ[F] ℂ).comp_algebraMap⟩

/-- An algebra structure over an intermediate field `E₀` of `E/ℚ` forming a scalar tower
with an `E`-algebra structure is the restriction of the `E`-algebra structure. -/
theorem algebra_eq_restrict {E : Type*} [Field E] [CharZero E] (E₀ : IntermediateField ℚ E)
    {A : Type*} [Ring A] [Algebra E A] (P : Algebra E₀ A)
    (h : @IsScalarTower E₀ E A _ _ P.toSMul) :
    P = IntermediateField.instAlgebraSubtypeMem E₀ := by
  refine Algebra.algebra_ext _ _ fun x => ?_
  exact @IsScalarTower.algebraMap_apply E₀ E A _ _ _ _ _ P h x

/-- **The one-place division datum over an even-degree totally real field.** -/
theorem harrisEvenOnePlaceDatum : HarrisEvenOnePlaceDatumStatement := by
  intro E _ _ _ E₀ K₀ _ hK₀ hK₀c hsup hEven r hr v hsplit
  obtain ⟨hquad, h₁, h₂, C, -, -, hvne, hall, -, -⟩ :=
    harrisCMCompositeSplitCenter E E₀ K₀ hsup v hsplit
  have hqK : IsQuadraticExtension ℚ K₀ := ⟨hK₀⟩
  have hcm : IsCMField K₀ := IsCMField.ofCMExtension ℚ K₀
  have hsplit₀ : IsSplitPlace E₀ E (v.under (𝓞 E₀)) := ⟨C⟩
  have hn : 1 < r + 1 := by omega
  have hpar : Odd (r + 1) ∨ 4 ∣ (r + 1) ∨ (Even (r + 1) ∧ Even (Module.finrank ℚ E₀)) := by
    rcases Nat.even_or_odd (r + 1) with h | h
    · exact Or.inr (Or.inr ⟨h, hEven⟩)
    · exact Or.inl h
  obtain ⟨A, ringA, algE₀, algE, tower, D, hdiv, hsig, hdivabove, hqs⟩ :=
    clozelOnePlaceExistence E₀ E (r + 1) (v.under (𝓞 E₀)) hn hsplit₀ hpar
  have halg := algebra_eq_restrict E₀ algE₀ tower
  subst halg
  -- The rational structure through `E`.
  let algℚ : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ E)
  have hfin : Module.Finite ℚ A := by
    have : Module.Finite E A := D.finite
    exact Module.Finite.trans E A
  -- A complex embedding above the distinguished real place.
  obtain ⟨-, τ₁, hτ₁, hother⟩ := hsig
  obtain ⟨e, he⟩ := exists_complexEmbedding_comp_eq_ofReal (L := E) τ₁
  have hbelow : realPlaceBelow E₀ e = τ₁ := (realPlaceBelow_eq_iff E₀ e τ₁).mpr he
  obtain ⟨C', hdist, hemb, hreflex⟩ :=
    Langlands.Shimura.harrisReflexAtEmbedding E₀ E K₀ (algebraMap K₀ E) e (r + 1) A D hEven
      (hbelow ▸ hτ₁) (fun τ hτ => hother τ (hbelow ▸ hτ))
  refine ⟨hquad, hcm, hqK, A, ringA, algE, algℚ, inferInstance, inferInstance, hfin, D, e, C',
    hdiv, hdist, hemb, hreflex, exists_realEmbedding_ne_of_even_finrank hEven _, hsplit₀,
    hdivabove, hqs, h₁, hvne, hall, hdivabove v h₁, hdivabove _ h₂, ?_⟩
  intro p hpv hpv'
  have hp : p.asIdeal.LiesOver (p.under (𝓞 E₀)).asIdeal := ⟨rfl⟩
  by_cases hu : p.under (𝓞 E₀) = v.under (𝓞 E₀)
  · rw [hu] at hp
    rcases hall p hp with h | h
    · exact absurd h hpv
    · exact absurd h hpv'
  · exact quasiSplitIsSplitAt E₀ E A (r + 1) D _ (hqs _ hu) p hp

end Langlands.Shimura.FiniteUnitary
