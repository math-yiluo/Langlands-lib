import Langlands.Representation.NormalizedIntertwining.Adjoint

/-!
# The two inputs of the adjoint property of normalized intertwining operators

Mœglin–Waldspurger (1989), §I.1 (4), p. 607, and the remark on p. 608 that (4) is immediate.
The adjoint property `AdjointStatement` combines two facts:

- the adjoint of the convergent unnormalized integral `M(σ, π, s)` for the `K`-pairings is the
  integral `M(σ⁻¹, σπ, -σs̄)` of the inverse permutation, up to the left translation by the
  product of the two Weyl representatives (`UnnormalizedAdjointStatement`);
- for irreducible admissible unitarizable `π`, `π'`, the Rankin–Selberg factors of `π' × π̃` are
  the complex conjugates of those of `π × π̃'`, the ε-factor up to the signs of the central
  characters at `-1` (`UnitaryPairFactorConjugationStatement`).

`AdjointReductionStatement` says that they imply `AdjointStatement`. The split follows
Shahidi (1983), Theorem 3.1 (b) and its proof, p. 289, which combines the adjoint of the
operators of Shahidi (1981), Propositions 2.4.2 and 3.1.4 (b), with the conjugation of the
L-factors of unitary pairs. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Polynomial

universe uF uV

/-- The adjoint of the unnormalized intertwining integral. Let `h_i` be invariant positive
definite Hermitian forms on the blocks `π_i`, `H` the form on `⊗_i π_{σ⁻¹ i}` with
`H(⊗ v_i, ⊗ w_i) = ∏_i h_{σ⁻¹ i}(v_i, w_i)`, `μ` a Haar measure on `K` and `μ_F` a Haar measure on
`F`. If `A : I(π, s) → I(σπ, σs)` is the intertwining integral of `σ` and
`A' : I(σπ, -σs̄) → I(σ⁻¹σπ, -s̄)` that of `σ⁻¹`, both for `μ_F` and convergent for every vector,
then for `f ∈ I(π, s)` and `g ∈ I(σπ, -σs̄)`
`∫_K H(g(k), (A f)(k)) dk = ∫_K H((A' g)(k), f(t k)) dk`, where `t = w_{σ⁻¹} w_σ` is the
product of the Weyl representatives of `σ⁻¹` (for the shape `σB`) and of `σ` (for `B`), and the
values of `A' g` and of `f` are read in `⊗_i π_{σ⁻¹ i}` through the reindexings of the tensor
factors. -/
def UnnormalizedAdjointStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p) (N : ℕ) (B : BlockShape N)
    (π : Blocks.{uF, uV} F.canonicalTopologicalData B)
    (h : ∀ i, letI := F.canonicalTopologicalData.topology
        InvariantPositiveForm (π i).representation)
    (σ : Equiv.Perm (Fin B.length))
    (H : BlockTensor F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π) →ₗ⋆[ℂ]
        BlockTensor F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π) →ₗ[ℂ] ℂ),
      (∀ v w : ∀ i, (permutedBlocks σ π i : Type uV),
        H (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
          ∏ i, (h (σ⁻¹ i)).inner (v i) (w i)) →
      letI := F.canonicalTopologicalData.topology
      letI := F.canonicalTopologicalData.generalLinearTopologicalGroup N
      letI : MeasurableSpace (maximalCompact F.canonicalTopologicalData N) := borel _
      ∀ (μ : Measure (maximalCompact F.canonicalTopologicalData N)), μ.IsHaarMeasure →
      letI : MeasurableSpace F.Carrier := borel F.Carrier
      ∀ (μF : Measure F.Carrier), μF.IsAddHaarMeasure →
      ∀ (s : Fin B.length → ℂ) A A',
        IsIntertwiningIntegral μF σ π s A →
        IsIntertwiningIntegral (B := permutedShape B σ) μF σ⁻¹ (permutedBlocks σ π)
          (permutedParameter σ fun i => -star (s i)) A' →
        ∀ f g,
          ∫ k, H (inducedEval g (k : GeneralLinear N F.Carrier))
              (inducedEval (A f) (k : GeneralLinear N F.Carrier)) ∂μ =
            ∫ k, H ((PiTensorProduct.reindex ℂ (fun i => (permutedBlocks σ π i : Type uV))
                  (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length))).symm
                  (inducedEval (A' g) (k : GeneralLinear N F.Carrier)))
              (PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
                (inducedEval f (weylRepresentative (F := F) (permutedShape B σ)
                    (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length)) *
                  weylRepresentative B σ * (k : GeneralLinear N F.Carrier)))) ∂μ

/-- Complex conjugation of the Rankin–Selberg factors of unitary pairs. Let `π` and `π'` be
irreducible admissible unitarizable representations of `GL_n(F)` and `GL_t(F)`. If
`L(s, π × π̃') = 1 / P(q^{-s})` and `L(s, π' × π̃) = 1 / P'(q^{-s})`, then `P'` is `P` with
conjugated coefficients. If `π(-1) = c` and `π'(-1) = c'`, `ε(s, π × π̃', ψ) = a q^{-ms}` and
`ε(s, π' × π̃, ψ) = a' q^{-m's}`, then `m' = m` and `a' = c^t c'^n ā`. -/
def UnitaryPairFactorConjugationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ) (n t : ℕ)
    (π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (π' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)),
    (letI := F.canonicalTopologicalData.topology;
      Representation.IsIrreducible π.representation ∧ π.IsAdmissible ∧
        IsUnitarizable π.representation) →
    (letI := F.canonicalTopologicalData.topology;
      Representation.IsIrreducible π'.representation ∧ π'.IsAdmissible ∧
        IsUnitarizable π'.representation) →
    letI := F.canonicalTopologicalData.topology
    letI := F.canonicalTopologicalData.generalLinearTopologicalGroup n
    letI := F.canonicalTopologicalData.generalLinearTopologicalGroup t
    (∀ P P' : ℂ[X],
        IsBlockPairLPolynomial.{uF, uV} F ψ ν π π'.contragredient P →
        IsBlockPairLPolynomial.{uF, uV} F ψ ν π' π.contragredient P' →
          P' = P.map (starRingEnd ℂ)) ∧
      ∀ c c' : ℂ, (∀ v, π.representation (-1) v = c • v) →
        (∀ v, π'.representation (-1) v = c' • v) →
        ∀ e e' : ℂˣ × ℤ,
          IsBlockPairEpsilonFactor.{uF, uV} F ψ ν π π'.contragredient e →
          IsBlockPairEpsilonFactor.{uF, uV} F ψ ν π' π.contragredient e' →
            e'.2 = e.2 ∧ (e'.1 : ℂ) = c ^ t * c' ^ n * starRingEnd ℂ (e.1 : ℂ)

/-- The adjoint property of the normalized operators follows from the adjoint property of the
unnormalized integrals and the conjugation of the Rankin–Selberg factors of unitary pairs. -/
def AdjointReductionStatement : Prop :=
  UnnormalizedAdjointStatement.{uF, max uF uV} →
    UnitaryPairFactorConjugationStatement.{uF, uV} → AdjointStatement.{uF, uV}

end Langlands.NormalizedIntertwining
