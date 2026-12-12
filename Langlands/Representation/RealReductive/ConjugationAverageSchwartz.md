# The `K`-conjugation average on the Schwartz space: proof

The module `Langlands.Representation.RealReductive.ConjugationAverageSchwartz` proves
`Langlands.RealReductive.ConjugationAverageSchwartzStatement` as the theorem
`Langlands.RealReductive.conjugationAverageSchwartz`.

## Statement

Let `R : RealReductiveGroup 𝔸 G` with Iwasawa coordinates `d`, and let
`f̄ = R.conjugationAverage f`, `f̄(x) = ∫_K f(k x k⁻¹) dk`, where `dk` is the normalized Haar
measure `R.maximalCompactHaar` of the maximal compact subgroup `K` (Wallach 1988, *Real
Reductive Groups I*, 7.4.4 (1), printed p. 245). Then

1. `f̄` lies in the Harish-Chandra Schwartz space `R.schwartzSpace d` of `⁰G` whenever `f` does
   (the space `𝒞(⁰G)` of Knapp 1986, §XII.4, printed p. 450);
2. for derivative words `left`, `right` on `Lie(⁰G)` and `r ≥ 0` there are `C ≥ 0` and finitely
   many words `left' i`, `right' i` and weights `s i` with
   `ν_{left, right, r}(f̄) ≤ C Σ_i ν_{left' i, right' i, s i}(f)` for every Schwartz function `f`,
   where `ν = schwartzDerivativeSeminorm d`.

In the proof all the weights `s i` equal `r`.

## Proof

The proof follows the standard argument: differentiate under the integral over the compact
group `K`, move the derivatives through the conjugation, and use the `K`-invariance of the
weights `Ξ` and `σ`.

### Conjugation and invariant derivatives

`zeroConj g x = g x g⁻¹` is conjugation on `⁰G`, and `zeroAd g` is the adjoint action
`X ↦ g X g⁻¹` on `Lie(⁰G)`, computed in `𝔸` and defined through the public adjoint action of
the exponential Lie algebra structure of the image of `⁰G` in `𝔸ˣ` (`IsExpLieAlgebra.adjoint`).
From `exp(Ad(g) X) = g exp(X) g⁻¹` (`zeroGroupExp_zeroAd`, by `NormedSpace.exp_units_conj`):

- the left and right invariant derivatives satisfy
  `L_X (F ∘ zeroConj k) = (L_{Ad(k) X} F) ∘ zeroConj k`, and likewise for `R_X`, so a mixed
  derivative along words `left`, `right` of `F ∘ zeroConj k` is the mixed derivative of `F` along
  the conjugated words, composed with `zeroConj k` (`mixedInvariantDerivative_comp_zeroConj`);
- a right invariant derivative at `g` is the left invariant derivative along `Ad(g⁻¹) X`
  (`rightInvariantDerivative_eq_left`).

### Expansion in a basis

For smooth `F`, `L_X F(g)` is the Fréchet derivative at `0` of `Y ↦ F(g exp Y)` applied to `X`
(`leftInvariantDerivative_eq_fderiv`), so it is linear in `X`; expanding `X` in a basis of
`Lie(⁰G)` gives `leftInvariantDerivative_basis` and `rightInvariantDerivative_basis`. The
smoothness predicate `IsSmoothOnZeroGroup` is preserved by composition with `zeroConj k`, by
invariant derivatives and by finite linear combinations. By induction on the words,
`exists_expansion` writes the mixed derivative along words conjugated by `k` as
`Σ_i c_i(k) • D_i F`, where the words `D_i` do not depend on `F` or `k` and each coefficient
`c_i` is a product of basis coordinates of `Ad(k) X`, hence continuous in `k`
(`continuous_repr_zeroAd`).

### Differentiation under the integral over `K`

`IsSmoothKFamily Ψ` says that for every word `w` the iterated left invariant derivatives
`L_w Ψ(k)` are smooth for each `k` and jointly continuous on `K × ⁰G`. The theorem
`IsSmoothKFamily.integral` shows that `x ↦ ∫_K Ψ(k)(x) dk` is smooth and that its left invariant
derivative along `X` is `x ↦ ∫_K L_X Ψ(k)(x) dk`. The proof transports the family to the closed
subgroup `H` of `𝔸ˣ` that is the image of `⁰G`, a Lie group through its exponential charts, and
applies `Langlands.Geometry.Manifold.contMDiff_integral_of_dominated_invariantDerivatives` there.
The derivative of the transported function along `X`, as a manifold derivative on `H`, is the
invariant derivative on `⁰G` (`groupDirectionalValue_range`). The dominating bound near a point
is a constant: `H` is locally compact, and the derivative is continuous on the compact set
`K × U` for a compact neighbourhood `U`. Right invariant derivatives pass under the integral
through `rightInvariantDerivative_eq_left`.

For smooth `f`, the family `k ↦ L_left R_right (f ∘ zeroConj k)` is such a family
(`isSmoothKFamily_mixed`): by the two preceding steps its derivatives are
`Σ_i c_i(k) (D_i f)(k x k⁻¹)`, continuous in `(k, x)`. Hence `f̄` is smooth
(`IsSmoothOnZeroGroup.conjugationAverage`) and
`L_left R_right f̄(x) = ∫_K L_left R_right (f ∘ zeroConj k)(x) dk`
(`mixedInvariantDerivative_conjugationAverage`).

### `K`-invariance of `σ` and `Ξ`

By the Cartan decomposition `G = K exp(𝔭)` (`cartanDecomposition`) and
`cartanLength_mul_exp_mul`, `σ(k₁ g k₂) = σ(g)` for `k₁, k₂ ∈ K`
(`cartanLength_compact_mul_compact`), so `σ(k x k⁻¹) = σ(x)` (`cartanLength_zeroConj`).
Similarly `Ξ(k x k⁻¹) = Ξ(x)` by `sphericalXi_mul_compact` and `sphericalXi_compact_mul`
(`sphericalXi_zeroConj`).

### The seminorm bound

Let `M_i = sup_K |c_i|`, finite as `K` is compact. For a Schwartz function `f`, the pointwise
bound `|D_i f(y)| ≤ ν_{D_i, r}(f) Ξ(y) (1 + σ(y))^{-r}` (`HarishChandraSchwartz.norm_le_of_nu`)
at `y = k x k⁻¹`, together with the invariance of `Ξ` and `σ`, gives
`|L_left R_right (f ∘ zeroConj k)(x)| ≤ A Ξ(x) (1 + σ(x))^{-r}` with
`A = Σ_i M_i ν_{D_i, r}(f)` for every `k`. Integrating over the probability space `K` gives the
same bound for `L_left R_right f̄`, and `nu_le_of_norm_le` turns it into
`ν_{left, right, r}(f̄) ≤ Σ_i M_i ν_{D_i, r}(f)` (`exists_seminorm_bound`). In particular these
seminorms of `f̄` are finite, which proves part 1; part 2 follows with `C = Σ_i M_i` after
indexing the words by `Fin n`.

## Dependencies

The proof uses private declarations of `Langlands.Representation.RealReductive.Schwartz` (the
exponential Lie group structure on the image of `⁰G` and its transport), opened with
`open private`. It uses no bound of the form `Ξ ≤ 1`: the domination needed to differentiate
under the integral comes from continuity and compactness.
