# Majorants and meromorphic presentations of archimedean intertwining operators

Let `F` be an `RCLike` field, so the archimedean cases are `ℝ` and `ℂ`. Write
`N = n₁ + ⋯ + n_m` for a block shape `B`, `M` for its Levi, `U_B` for the
unipotent radical of its upper parabolic, and `K` for `O(N)` or `U(N)`. The
declarations use an additive Haar measure `μ` on `F`. Each coordinate of an
intertwining integral carries this same measure, allowing arbitrary Haar
normalization.

For a block permutation `σ`, write `inv(σ) = {(i,j) | i < j, σ(i) > σ(j)}`
and `ℓ(σ) = |inv(σ)|`. The representative `w_σ` is the Tits lift of the
coordinate permutation that moves each block in order to its new position.
The map `x ↦ n(x)` parametrizes `N_σ = U_{σB} ∩ w_σ U_B⁻ w_σ⁻¹`.
The coordinates consist of the `n_i n_j` entries of the upper block
`(σ(j), σ(i))` for each `(i,j) ∈ inv(σ)`. A product over zero coordinates is
the measure of mass one on a point.

## Integrability of continuous majorants

`IntertwiningMajorantIntegrabilityFor F` assumes the Borel σ-algebra on `F`.
For every `μ`, `B`, `σ`, and `c₀ ∈ ℝ` it asks for a real `c` with the following
property. Let `λ ∈ ℝ^m` satisfy `λ_i − λ_j > c` for every `(i,j) ∈ inv(σ)`.
For every continuous `Φ : GL_N(F) → ℝ` such that

```text
|Φ(m u k)| ≤ (∏_i |det m_i|_F^(λ_i + ρ_i)) H(m)^c₀
```

for all `m ∈ M`, `u ∈ U_B` and `k ∈ K`, the function
`x ↦ Φ(w_σ⁻¹ n(x) g)` is integrable for the product of `μ` on the
coordinates of `N_σ`, for every `g ∈ GL_N(F)`. Here `|·|_F` is the normalized
absolute value, `ρ_i = blockHalfExponent B.size i` accounts for the square
root of the parabolic modulus, and `H(m) = max(1, ‖m‖, ‖m⁻¹‖)` uses the
maximum absolute row-sum norm on the ambient matrices. The block Iwasawa
decomposition makes the bound applicable on all of `GL_N(F)`. The cone constrains the gaps for
the integrated roots. A sufficiently steep decreasing `λ` lies in it.
The same threshold serves every `λ`, `Φ` and `g` with the stated hypotheses.
Continuity gives measurability and allows majorants obtained by taking a
supremum over compact sets of parameters.

`IntertwiningMajorantIntegrability` is the conjunction of
`IntertwiningMajorantIntegrabilityFor ℝ` and
`IntertwiningMajorantIntegrabilityFor ℂ`, using Mathlib's Borel
measurable spaces `Real.measurableSpace` and `Complex.measurableSpace`.

### The Borel hypothesis

The fixed-field integrability proposition requires `BorelSpace F`.
For example, equip `ℝ` with the trivial σ-algebra. The measure `dirac 0`
then assigns mass one to every nonempty set. It is translation invariant
on the measurable sets `∅` and `ℝ`, is finite on compact sets, and is
regular. Every nonempty open set contains a singleton compact of mass one,
and outer regularity on `∅` and `ℝ` follows from those sets being open.
Thus this measure satisfies the additive Haar interface.
For two singleton blocks, take `σ` to be their exchange, `c₀ = 0`, and
`g = 1`. The positive spherical flat section for `λ` attains the displayed
majorant in Iwasawa coordinates. On the one inversion coordinate it gives
`(1 + x²)^(-(λ₁ − λ₂ + 1)/2)`. For any proposed `c`, take
`λ₁ − λ₂ > max(c,0)`. This function is nonconstant, while strongly
measurable scalar functions for the trivial σ-algebra are constant and
the only null set is empty. The integrand therefore fails integrability.

### Provenance and the weight shift

Harish-Chandra's convergence lemma gives absolute convergence, uniform
for `g` in compact subsets of the group, of the integral of
the normalized spherical section `Ξ_{0M,ν}` over the opposite radical
when the real root gaps are positive. With singleton blocks and the
longest permutation this gives the unweighted spherical convergence
input, and on the embedded rank-one group it gives the convergence
input for each inverted pair. A. Borel and N. Wallach, *Continuous
cohomology, discrete subgroups, and representations of reductive groups*,
2nd ed., AMS, 2000, Chapter IV, Lemma 4.2, printed p. 84 (PDF p. 103).

For general `σ`, let `τ` be the coordinate permutation underlying `w_σ`.
Then `L(x) = w_σ⁻¹ n(x) w_σ` is lower unitriangular, with entries `(q,p)`
indexed by `(p,q) ∈ inv(τ)`. Each such pair joins distinct blocks. For
each inverted block pair, all coordinate pairs belonging to its two
blocks occur. The coordinate reordering and signs preserve the product
of Borel Haar measures.

Use the upper triangular decomposition `h = T(h) k(h)` with positive
diagonal entries `a_p(h)`, obtained by Gram–Schmidt from the last row
upward. The block diagonal of `T(h)` is its Levi factor. The blocks of
this Levi factor and its inverse are compressions of `T(h)` and
`T(h)⁻¹`, so `H(m) ≤ H(T(h))` by the row-sum norm. Each row of `k(h)`
and of `k(h)⁻¹` has Euclidean norm one. By Cauchy–Schwarz its absolute
row sum is at most `√N`. For `N ≥ 1`, submultiplicativity therefore
gives `H(T(h)) ≤ H(h) H(k(h)⁻¹) ≤ √N H(h)`. If `d = [F : ℝ]`,
the determinant factor of block `i` is `∏_{p in i} a_p(h)^d`.

For a lower unitriangular `L`, let `D_q = ∏_{p≥q} a_p(L)` be the volume
of the suffix of rows beginning at `q`. The minor of those rows on the
suffix columns is `1`, and the minor on columns `p,q+1,…,N` has absolute
value `|L_qp|` for `p < q`. The sum-of-squares formula for row volume
therefore gives `D_q ≥ 1` and `|L_qp| ≤ D_q`. The finite nilpotent series
for `L⁻¹` gives, for `N ≥ 2`,

```text
H(L) ≤ C_N (∏_{q=2}^N D_q)^(N−1).
```

For the actual argument of `Φ` write `h = L S`, with `S = w_σ⁻¹ g`
fixed. Submultiplicativity controls `H(h)` by `H(L) H(S)`. Exterior powers
of `S` and `S⁻¹` compare each suffix volume of `h` in both directions
with that of `L`. Taking ratios compares `a_p(h)` with `a_p(L)` up to
positive factors bounded independently of `x`. Since
`∏_{q=2}^N D_q = ∏_{p=1}^N a_p(L)^(p−1)`, the weight can be absorbed
into the spherical section by adding the fixed shifts
`r_p = (p−1)(N−1) max(c₀,0)/d` to the normalized exponents at each
coordinate. For `c₀ ≤ 0` the height weight is at most one. For `c₀ > 0`
the factor `(√N)^c₀` goes into the multiplicative constant along with
the other factors depending on the fixed data `N`, `c₀`, `g` and `λ`.
For `N ≤ 1` the inversion domain is a point.

Write the resulting minimal-parabolic exponent as `ν_p + ρ⁰_p`, where
`ρ⁰_p = (N+1−2p)/2` and `ν_p = λ_{b(p)} + ρ_{b(p)} + r_p − ρ⁰_p`
for the block index `b(p)` of coordinate `p`. In the
Gindikin–Karpelevich factorization, a reduced word for `τ` uses exactly
the root groups for `inv(τ)`. Multiplication of these root factors is
triangular in the entry coordinates ordered by distance from the
diagonal, with unit Jacobian. Each cross term for an entry uses
shorter distances, so this change of variables preserves the product
measure. The factorization of the positive spherical integral gives
one factor per `(p,q) ∈ inv(τ)`. Rank-one Iwasawa decomposition gives
the integrand `(1 + ‖y‖²)^(-d(ν_p − ν_q + 1)/2)` on `F`. Positivity
permits iterated integration by Tonelli. Each factor is integrable for
`ν_p − ν_q > 0`. The finitely many offsets
`(ν_p − ν_q) − (λ_{b(p)} − λ_{b(q)})` are fixed, so a single threshold
on the block gaps ensures all these inequalities. This derives the
weighted majorant assertion on the coordinates of the partial radical.
The factorization used here is the rank-one composition in Borel and
Wallach, Chapter V, §4.5, (6) and its proof, printed pp. 106–107
(PDF pp. 125–126).

## Presentation existence for principal series

`PrincipalSeriesPresentationExistenceFor F` restricts
`UnnormalizedPresentationExistenceFor F` to the Borel measurable
space on `F` and to `n_i = 1` for every block.
For every `μ` and such `B`, every family `π` of irreducible admissible
blocks of `GL₁(F)`, and every `σ`, it asks for a presentation of
`M(σ,π,s) : I(π,s) → I(σπ,σs)`. The singleton blocks give normalized
induction from the minimal parabolic. The rearranged blocks and
parameters in the target are reindexed by `σ⁻¹`.

A presentation has an entire denominator `den` on `ℂ^m` with
`den(s) ≠ 0` somewhere, and a numerator of `(𝔤,K)`-maps
`num(s) : I(π,s) → I(σπ,σs)` on `K`-finite vectors. A linear numerator
on the fixed compact chart is entire at every input and evaluation
point and agrees with `num(s)` through compact restriction. There is
one real threshold `c` such that for every `s` satisfying
`Re(s_i − s_j) > c` on `inv(σ)`, the denominator is nonzero and for
every `K`-finite `f` and every `g` the integral
`∫ f(w_σ⁻¹ n(x) g) d(∏ μ)(x)` converges absolutely and equals
`(den(s)⁻¹ num(s) f)(g)`. This condition uses the same denominator for
all `K`-types.

`PrincipalSeriesSimplePresentationFor F` restricts the preceding
proposition to `σ = (i j)` with `j = i+1`. The adjacency hypothesis
leaves one inverted pair and one coordinate in `F`, making this the
rank-one case of principal-series existence.

The trivial σ-algebra example above also explains the Borel
hypothesis for both presentation propositions. Take both inducing
representations to be the trivial representation of `GL₁(ℝ)`. For real
parameters the positive flat section is the smooth right `O(2)`-fixed
vector of the normalized principal series. Its integral at `g = 1`
fails absolute convergence for `μ = dirac 0` in the trivial σ-algebra,
for arbitrarily large positive parameter gaps. The exchange of the
two blocks is adjacent, so the same example applies to the simple
presentation proposition.

The rank-one continuation uses the Iwasawa decomposition on those two
coordinates. Expanding
the compact functions for each finite set of `K`-types reduces the
integrals to beta integrals with meromorphic gamma-function
expressions. A presentation also requires the common denominator and
the equality on a cone described above.

## Composition of presentations

`UnnormalizedPresentationCompositionFor F` assumes the Borel σ-algebra on
`F`. It concerns every `μ`, arbitrary block shape `B`, irreducible admissible blocks `π`, and
block permutations `σ₁`, `σ₂` satisfying
`ℓ(σ₁σ₂) = ℓ(σ₁) + ℓ(σ₂)`. If presentations exist for
`M(σ₂,π,s)` and `M(σ₁,σ₂π,σ₂s)`, then a presentation exists for
`M(σ₁σ₂,π,s)`. The second presentation starts from the permuted
shape `σ₂B` with its permuted blocks. Both integrals use the same `μ`
on each coordinate.

Arthur assumes compatible invariant measures. His property (J2)
composes unnormalized operators when the
distance between the initial and final parabolic chambers is the sum
of the two distances through the intermediate chamber. For the block
orders here, the distances count the pairs whose order changes.
Length additivity ensures each reversed pair crosses in exactly one
step, and then the coordinate permutations also have additive
lengths. The Tits lifts satisfy `w_σ = w₁ w₂` for `σ = σ₁σ₂` with
`w₁` taken in shape `σ₂B`. The change of variables
`(n₂,n₁) ↦ (w₁ n₂ w₁⁻¹) n₁` joins disjoint inverted root groups.
After a signed coordinate permutation the product adds terms in shorter
root coordinates to each entry above the diagonal. Successive translations
preserve the product of the Borel Haar measures. In particular
`w_σ⁻¹ n = w₂⁻¹ n₂ w₁⁻¹ n₁`, so Fubini gives the product identity
on a common cone of absolute convergence. The final inversion
inequalities contain both sets of inequalities for the factors,
with the second set pulled back along `s ↦ σ₂s`.
J. Arthur, *Intertwining operators and residues I. Weighted characters*,
J. Funct. Anal. 84 (1989), measure convention on printed p. 25 (PDF p. 7)
and §1, (1.1) and property (J2), printed p. 26 (PDF p. 8).

The coordinate map uses the Borel hypothesis. For example, on `ℂ`
equip the field with the σ-algebra of the preimages of real Borel sets
under `Re`. Assign each such cylinder the Lebesgue measure of its base.
This measure is translation invariant. The measure of an arbitrary
set is the outer measure of its real projection, so compact sets have
finite measure. Projections of nonempty open sets are open and have positive
measure. For inner regularity on open sets, project an increasing
compact exhaustion. For outer regularity, pull back open supersets
of the real projections. Thus the measure satisfies the additive
Haar interface. Take three singleton blocks with `σ₂ = (12)(23)`
and `σ₁ = (23)`, of lengths two and one, with product of length three.
For `n₂ = I + a E₁₂ + b E₁₃` and `n₁ = I + t E₂₃`, the `(1,3)` entry
of the coordinate map is `−a + b t`, where `Eᵢⱼ` is a matrix unit.
The real part of this entry varies with the imaginary parts of `b` and
`t` on each fiber of `(Re a, Re b, Re t)`. The map is therefore
nonmeasurable for those cylinder σ-algebras.

The two input presentations supply the numerators to compose and a
candidate denominator `den₁(σ₂s) den₂(s)`. The denominator is entire
and nonzero on a translated cone for the product permutation.
The irreducible admissible block hypothesis is the class of inducing
data in the existence proposition. Admissibility makes the
intermediate compact picture finite-dimensional on each finite set
of `K`-types, by Frobenius reciprocity for the compact picture induced
from `K ∩ M`. For a fixed `K`-finite input, the first
numerator applied in the composition stays in such a space.
Finitely many chart evaluations recover its coordinates there, so
their pointwise holomorphy gives holomorphic coordinates for the
composition. To extend this chart composition to arbitrary inputs
of `CompactChart`, one can precompose with a fixed linear projection
onto the parameter-independent compact picture of the source.

## Reductions over ℝ and ℂ

Each reduction below is the conjunction of the indicated implication
for `F = ℝ` and for `F = ℂ` with their Borel σ-algebras.

- `PrincipalSeriesPresentationReduction` uses
  `IntertwiningMajorantIntegrabilityFor F → PrincipalSeriesPresentationExistenceFor F`.
  This internal reduction isolates passage from convergence and local
  domination to presentations for all permutations of singleton blocks.
  The identity uses the identity map and denominator one because its
  inversion domain is a point. Every other permutation can be built by
  length-additive multiplication of adjacent transpositions.
- `UnnormalizedPresentationComposition` uses
  `IntertwiningMajorantIntegrabilityFor F → UnnormalizedPresentationCompositionFor F`.
  This internal reduction isolates using majorant integrability for
  the absolute convergence needed in the product formula, together
  with the compact-chart composition.
- `PrincipalSeriesSimplePresentationReduction` uses
  `IntertwiningMajorantIntegrabilityFor F → PrincipalSeriesSimplePresentationFor F`.
  This internal reduction isolates the argument from rank-one
  convergence and local domination to an entire numerator after
  multiplication by a common denominator.
