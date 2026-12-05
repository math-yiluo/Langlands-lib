# Complex conjugation on the similitude group: `𝔤_ℂ`, `U(𝔤_ℂ)` and automorphic forms

Module `Langlands.Shimura.Unitary.SimilitudeComplexConjugation`.

Let `GG` be the similitude group of a central simple unitary datum `D` with Harris charts `C`.
Its complexified Lie algebra is `𝔤_ℂ = ℂ ⊗_ℝ 𝔤` (`D.complexLieAlgebra`). Its space of automorphic
forms is `𝒜(GG)` (`D.automorphicForms C`, module
`Langlands.Shimura.Unitary.SimilitudeAutomorphicForms`). This file shows that complex conjugation
respects every structure used in the predicate `IsCohomologicalAutomorphicFinitePart`: the pair
`(𝔤_ℂ, K_∞)`, the action of `U(𝔤_ℂ)` and of its centre on smooth functions, and the space of
automorphic forms with its three actions. The facts are standard. The proofs follow the
definitions of the Library.

## Conjugation of `𝔤_ℂ`

`complexLieConj : D.complexLieAlgebra →ₛₗ[starRingEnd ℂ] D.complexLieAlgebra` is the
conjugate-linear map `z ⊗ X ↦ z̄ ⊗ X` (`complexLieConj_tmul`). Each of its properties is checked
on pure tensors:

- `complexLieConj_complexLieConj`: it is an involution;
- `complexLieConj_lie`: it respects brackets
  (`LieAlgebra.ExtendScalars.bracket_tmul`);
- `complexLieConj_complexAdjoint`: it commutes with the complexified adjoint action
  `D.complexAdjoint k` of every `k ∈ GG(ℝ)`.

`complexLieConj_mem_complexArchimedeanCentralizerLie` states that `complexLieConj` preserves
`𝔨_ℂ = D.complexArchimedeanCentralizerLie C`. This is the Lie span of the vectors `1 ⊗ X` with
`X ∈ 𝔨`, and each of these vectors is fixed. The elements whose conjugate lies in `𝔨_ℂ` form a
Lie subalgebra, because `complexLieConj` is additive, conjugate-linear and respects brackets.
This subalgebra contains the generators, so it contains `𝔨_ℂ`.

`isConjugation_archimedeanPair` combines these facts: `complexLieConj` is a conjugation of the
pair data `D.archimedeanPair C`, in the sense of
`Langlands.Archimedean.HarishChandraPair.IsConjugation` (module
`Langlands.Representation.Archimedean.GKModuleConjugation`). The tangent vectors of curves in
`K_∞` have the form `1 ⊗ X`, and conjugation fixes them.

## Conjugation of `U(𝔤_ℂ)` and its centre

- `ConjEnvelopingAlgebra` is `U(𝔤_ℂ)` with complex scalars acting through their conjugates.
  `conjGenerator : 𝔤_ℂ →ₗ⁅ℂ⁆ ConjEnvelopingAlgebra`, `x ↦ ι(x̄)`, is a map of complex Lie
  algebras.
- `envelopingConj : U(𝔤_ℂ) →+* U(𝔤_ℂ)` is the ring endomorphism induced by `conjGenerator`
  through the universal property of `U(𝔤_ℂ)`. It sends `ι(x)` to `ι(x̄)` and `c · 1` to
  `c̄ · 1`. It is an involution (`envelopingConj_envelopingConj`), hence bijective
  (`envelopingConj_bijective`).
- `envelopingConj_mem_center` and `centerConj`: `envelopingConj` preserves the centre `Z(𝔤_ℂ)`,
  and its restriction to the centre is surjective (`centerConj_surjective`).

## Conjugation of smooth functions

- `isSmoothReal_conj` and `smoothConj`: the pointwise conjugate of a smooth function on
  `GG(ℝ) × GG(𝔸_f)` is smooth, because the real-linear map `Complex.conjCLE` is smooth.
  `smoothConj` is the conjugate-linear map `φ ↦ φ̄`, and `smoothConj_smoothConj` shows that it is
  involutive.
- `smoothConj_realTranslation` and `smoothConj_finiteTranslation`: `φ ↦ φ̄` commutes with right
  translations.
- `smoothConj_smoothDerivative`: it commutes with the right derivative along a real
  `X ∈ 𝔤`, by Mathlib's `deriv.star`. `smoothConj_smoothLie` gives
  `conj(R(x) φ) = R(x̄) φ̄` for `x ∈ 𝔤_ℂ`, checked on `x = z ⊗ X`.
- `conjEnd T = conj ∘ T ∘ conj` is conjugation of operators on smooth functions.
  `conjEnd_smoothLie` gives `conjEnd (R(x)) = R(x̄)`.
- `envelopingAction_envelopingConj`: `U(ū) = conj ∘ U(u) ∘ conj`. The map
  `u ↦ conj ∘ U(ū) ∘ conj` is a homomorphism of complex algebras that agrees with `R` on `𝔤_ℂ`.
  By uniqueness in the universal property (`UniversalEnvelopingAlgebra.lift_unique`) it equals
  the action `U`. `smoothConj_envelopingAction` and `smoothConj_centerAction` are the pointwise
  forms.

## Conjugation of automorphic forms

`smoothConj_mem_smoothAutomorphicForms` states that the conjugate of an automorphic form is
automorphic. Each condition is checked as follows.

- Left `GG(ℚ)`-invariance and right invariance under a compact open subgroup are pointwise
  conditions, so they pass to `φ̄`.
- `K_∞`-finiteness and `Z(𝔤_ℂ)`-finiteness follow from
  `Langlands.FiniteVectors.IsFiniteVector.map_conj`. For `Z(𝔤_ℂ)` this uses the surjection
  `centerConj` and `smoothConj_centerAction`.

On automorphic forms:

- `automorphicConj` is the conjugate-linear map `φ ↦ φ̄`. It is involutive
  (`automorphicConj_automorphicConj`), and `automorphicConjEquiv` is the corresponding
  conjugate-linear bijection.
- `automorphicConj_automorphicKAction` and `automorphicConj_automorphicFiniteAction`: it commutes
  with right translation by `K_∞` and by `GG(𝔸_f)`.
- `automorphicConj_automorphicLie`: it carries `R(x)` to `R(x̄)`, that is,
  `conj(R(x) φ) = R(x̄) φ̄`.

Each of these three identities is checked after the injective map `automorphicToSmooth` to
smooth functions.
