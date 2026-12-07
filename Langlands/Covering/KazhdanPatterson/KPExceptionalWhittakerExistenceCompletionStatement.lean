import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceStatement
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceLocalCover

/-! # Corollary II.2.6 of Kazhdan–Patterson at the completions of a totally imaginary field

Kazhdan and Patterson (Metaplectic forms, §II.2) deduce Corollary II.2.6 from Theorems I.3.5
and II.2.5. Theorem I.3.5 applies directly when `|n|_F = 1`, including in positive
characteristic because the existence of a primitive `n`-th root of unity forces `n` to be
prime to the characteristic. In the mixed-characteristic case `|n|_F ≠ 1`, applying
Theorem II.2.5 uses a realization of `F` as the completion `k_v` of a totally imaginary
number field containing the `n`-th roots of unity and of the local exceptional
representation as a local component of an exceptional automorphic representation.
`KPExceptionalWhittakerExistenceCompletionStatement` is the conclusion of the corollary
over the finite completions `k_v` of these number fields, for the
Kazhdan–Patterson covers of `GL_{r+1}(k_v)` built from the arithmetic Hilbert symbol of `k_v`
or its inverse, in every residue characteristic.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open IsDedekindDomain NumberField

universe u

/-- Kazhdan–Patterson, Corollary II.2.6, at the finite places of a totally imaginary number
field: let `K` be a totally imaginary number field containing a primitive `n`-th root of unity
and `v` a finite place of `K`. For the parameter `c` cover of `GL_{r+1}(K_v)` built from the
arithmetic Hilbert symbol of the completion `K_v` (`kpFinitePlaceArithmeticPairing`) or its
inverse, the space of Whittaker functionals on every exceptional representation is nonzero when
`kpFreeDotOrbitImageCount (r + 1) n c` is positive, and has dimension `1` when that number is
`1`. The binders after the choice of `K`, `n`, `hζ` and `v` are those of
`KPExceptionalWhittakerExistenceStatement` at the local field `K_v`. -/
def KPExceptionalWhittakerExistenceCompletionStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)) (r : ℕ)
    (H : (HeightOneSpectrum.adicAbv K v).Completionˣ →*
      (HeightOneSpectrum.adicAbv K v).Completionˣ →*
        rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion),
    (H = kpFinitePlaceArithmeticPairing hζ v ∨ H = (kpFinitePlaceArithmeticPairing hζ v)⁻¹) →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection (r + 1) (HeightOneSpectrum.adicAbv K v).Completion).ker ≤
        Subgroup.center (TypeASteinbergGroup (r + 1) (HeightOneSpectrum.adicAbv K v).Completion))
      (ψ : (typeASteinbergProjection (r + 1) (HeightOneSpectrum.adicAbv K v).Completion).ker →*
        rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let σ := steinbergKPCocycle hc ψ n (kpFinitePlace_natCast_ne_zero v)
      (kpFinitePlace_rootsOfUnity_pow v) H c
    ∀ hσ, KPExceptionalWhittakerExistenceAtCover σ H c (kpFinitePlace_natCast_ne_zero v)
      (kpFinitePlace_rootsOfUnity_pow v) hσ

end Langlands.KazhdanPatterson
