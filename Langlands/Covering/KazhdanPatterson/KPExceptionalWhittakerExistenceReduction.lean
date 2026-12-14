import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceTransportProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerDimensionProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceCompletionStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceCases
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceCompletionModel
import Langlands.Global.Arithmetic.HarrisPlaceFromEmbedding
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Corollary II.2.6 of Kazhdan–Patterson from Theorem I.3.5, the global case and transport

Kazhdan and Patterson (Metaplectic forms, §II.2, Corollary II.2.6, p. 127) deduce the corollary
at a nonarchimedean local field `F` containing the `n`-th roots of unity from Theorem I.3.5 when
the residue characteristic does not divide `n`, and otherwise from their global Theorem II.2.5,
by realizing `F` as the completion of a totally imaginary number field. This module carries out
the deduction using three Library statements.

* `KPExceptionalWhittakerDimensionStatement` (Theorem I.3.5), used through
  `kpExceptionalWhittakerExistence_of_dimensionStatement` when `F` has positive characteristic.
* `KPExceptionalWhittakerExistenceCompletionStatement` (the corollary at the completions `K_v`
  of totally complex number fields containing a primitive `n`-th root of unity).
* `KPExceptionalWhittakerExistenceTransportStatement` (invariance of the conclusion under
  isomorphisms of topological fields).

`exists_totallyComplex_completion_of_primitiveRoots` shows
that a characteristic-zero nonarchimedean local field containing a primitive `n`-th root of
unity is the completion of a totally complex number field containing one, by an isomorphism
continuous in both directions.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open IsDedekindDomain NumberField

universe u

/-- A characteristic-zero nonarchimedean local field `F` containing a primitive `n`-th root of
unity is the completion `K_v = (HeightOneSpectrum.adicAbv K v).Completion` of a totally complex
number field `K` containing a primitive `n`-th root of unity, at a finite place `v`, by a ring
isomorphism continuous in both directions. `K` is the subfield of `F` generated over a dense
totally complex number field (`JacquetLanglands.exists_totallyComplex_completion`) by a
primitive `n`-th root of unity of `F`. -/
theorem exists_totallyComplex_completion_of_primitiveRoots
    (F : Type u) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (_ : IsTotallyComplex K)
      (_ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K))
      (e : (HeightOneSpectrum.adicAbv K v).Completion ≃+* F),
      Continuous e ∧ Continuous e.symm := by
  obtain ⟨K₀, _, _, _, v₀, -, -, e₀, -, -, -, he₀, -⟩ :=
    Langlands.JacquetLanglands.exists_totallyComplex_completion F
  let j₀ : K₀ →+* F := e₀.toRingHom.comp (algebraMap K₀ (v₀.adicCompletion K₀))
  have hj₀ : DenseRange j₀ :=
    e₀.surjective.denseRange.comp (HeightOneSpectrum.denseRange_algebraMap K₀ v₀) he₀
  obtain ⟨ζ, hζ⟩ := hζ
  have hprim : IsPrimitiveRoot ζ n := (mem_primitiveRoots (NeZero.pos n)).mp hζ
  let : Algebra K₀ F := j₀.toAlgebra
  let K := IntermediateField.adjoin K₀ {ζ}
  have hint : IsIntegral K₀ ζ := (hprim.isIntegral (NeZero.pos n)).tower_top
  have : FiniteDimensional K₀ K := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField K := NumberField.of_module_finite K₀ K
  have : IsTotallyComplex K := isTotallyComplex_of_algebra K₀ K
  have hζK : (primitiveRoots n K).Nonempty := by
    refine ⟨⟨ζ, IntermediateField.mem_adjoin_simple_self K₀ ζ⟩, ?_⟩
    rw [mem_primitiveRoots (NeZero.pos n)]
    exact IsPrimitiveRoot.coe_submonoidClass_iff.mp hprim
  let j : K →+* F := (IntermediateField.val K).toRingHom
  have hj : DenseRange j := by
    refine Dense.mono ?_ hj₀
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap K₀ K x, rfl⟩
  let := LocalGalois.localNormedField F
  have := LocalGalois.localNormedField_complete F
  have := LocalGalois.localNormedField_ultrametric F
  obtain ⟨φ, hφ, hφs, -⟩ := Global.FieldRealization.exists_densePrime_completion j hj
  let w := Global.FieldRealization.densePrime j hj
  refine ⟨K, inferInstance, inferInstance, inferInstance, hζK, w,
    (finitePlaceCompletionRingEquiv w).trans φ, ?_, ?_⟩
  · exact hφ.comp (finitePlaceCompletionContinuousMulEquiv w).continuous
  · exact (finitePlaceCompletionContinuousMulEquiv w).symm.continuous.comp hφs

/-- The Library statement at the completions of totally complex number fields gives the conclusion
of Corollary II.2.6 at each such completion, in the form `KPExceptionalWhittakerExistenceAt`. -/
theorem kpExceptionalWhittakerExistenceAt_completion
    (h : KPExceptionalWhittakerExistenceCompletionStatement.{u}) (K : Type u) [Field K]
    [NumberField K] [IsTotallyComplex K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)) (r : ℕ) :
    KPExceptionalWhittakerExistenceAt (HeightOneSpectrum.adicAbv K v).Completion r n := by
  intro _ _ H hH c hc ψ hψ _ _ hσ
  exact h K n hζ v r H hH c hc ψ hψ hσ

/-- In a nonarchimedean local field of positive characteristic `p`, a nonzero natural number has
normalized absolute value `1` because its image lies in the prime field, so its `(p - 1)`-st power is
`1`. -/
theorem residueNormalizedAbsoluteValue_natCast_eq_one_of_not_charZero
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hF : ¬ CharZero F) {n : ℕ} (hn : (n : F) ≠ 0) :
    LocalField.residueNormalizedAbsoluteValue F (n : F) = 1 := by
  obtain ⟨p, hp⟩ := CharP.exists F
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hF (CharP.charP_to_charZero F)
  have hpp : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp0
  have : Fact p.Prime := ⟨hpp⟩
  have hcast : ZMod.castHom (dvd_refl p) F (n : ZMod p) = (n : F) :=
    map_natCast (ZMod.castHom (dvd_refl p) F) n
  have hnp : (n : ZMod p) ≠ 0 := by
    intro h0
    apply hn
    rw [← hcast, h0, map_zero]
  have hpow : (n : F) ^ (p - 1) = 1 := by
    rw [← hcast, ← map_pow, ZMod.pow_card_sub_one_eq_one hnp, map_one]
  have habs : LocalField.residueNormalizedAbsoluteValue F (n : F) ^ (p - 1) = 1 := by
    rw [← map_pow, hpow, map_one]
  exact (pow_eq_one_iff_of_nonneg (AbsoluteValue.nonneg _ _)
    (Nat.sub_ne_zero_of_lt hpp.one_lt)).mp habs

/-- Kazhdan–Patterson, Corollary II.2.6, follows from Theorem I.3.5
(`KPExceptionalWhittakerDimensionStatement`), the corollary at the completions of totally complex
number fields (`KPExceptionalWhittakerExistenceCompletionStatement`) and its invariance under
isomorphisms of local fields (`KPExceptionalWhittakerExistenceTransportStatement`). In positive
characteristic `|n|_F = 1` and Theorem I.3.5 applies. In characteristic zero `F` is realized as
such a completion. -/
theorem kpExceptionalWhittakerExistence_of_statements
    (hdim : KPExceptionalWhittakerDimensionStatement.{u})
    (hglob : KPExceptionalWhittakerExistenceCompletionStatement.{u})
    (htr : KPExceptionalWhittakerExistenceTransportStatement.{u, u}) :
    KPExceptionalWhittakerExistenceStatement.{u} := by
  intro F _ _ _ _ r n _
  change KPExceptionalWhittakerExistenceAt F r n
  by_cases h0 : CharZero F
  · intro hζ
    obtain ⟨K, _, _, _, hζK, v, e, he, hes⟩ :=
      exists_totallyComplex_completion_of_primitiveRoots F n hζ
    exact htr _ F e he hes r n (kpExceptionalWhittakerExistenceAt_completion hglob K n hζK v r) hζ
  · intro hζ hn H hH c hc ψ hψ
    exact kpExceptionalWhittakerExistence_of_dimensionStatement hdim r n hζ hn H hH c hc ψ hψ
      (residueNormalizedAbsoluteValue_natCast_eq_one_of_not_charZero h0 hn)

/-- Kazhdan–Patterson, Corollary II.2.6, follows from Theorem I.3.5
(`KPExceptionalWhittakerDimensionStatement`) and the corollary at the completions of totally
complex number fields (`KPExceptionalWhittakerExistenceCompletionStatement`). The invariance under
isomorphisms of local fields is `kpExceptionalWhittakerExistenceTransport`. -/
theorem kpExceptionalWhittakerExistence_of_dimension_completion
    (hdim : KPExceptionalWhittakerDimensionStatement.{u})
    (hglob : KPExceptionalWhittakerExistenceCompletionStatement.{u}) :
    KPExceptionalWhittakerExistenceStatement.{u} :=
  kpExceptionalWhittakerExistence_of_statements hdim hglob
    kpExceptionalWhittakerExistenceTransport.{u, u}

/-- Kazhdan–Patterson, Corollary II.2.6, follows from the corollary at the completions of totally
complex number fields (`KPExceptionalWhittakerExistenceCompletionStatement`). Theorem I.3.5 is
`kpExceptionalWhittakerDimension`. -/
theorem kpExceptionalWhittakerExistence_of_completion
    (hglob : KPExceptionalWhittakerExistenceCompletionStatement.{u}) :
    KPExceptionalWhittakerExistenceStatement.{u} :=
  kpExceptionalWhittakerExistence_of_dimension_completion kpExceptionalWhittakerDimension.{u} hglob

end Langlands.KazhdanPatterson
