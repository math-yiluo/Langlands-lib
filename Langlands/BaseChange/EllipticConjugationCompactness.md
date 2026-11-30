# Conjugates of compact sets of regular elliptic elements of GL_n

Lean module: `Langlands.BaseChange.EllipticConjugationCompactness`, namespace
`Langlands.BaseChange`. The module proves a compactness lemma for conjugates of elements of
`GL_n(F)` with irreducible characteristic polynomial, together with the matrix facts it uses.
All proofs are complete.

## Setting

`F` is a field with `[ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]`, and
`|·|` is `LocalField.residueNormalizedAbsoluteValue F`. `GL_n(F)` is `GeneralLinear n F`, the units
of the matrix ring, with Mathlib's topology on units. `entryNorm` is the largest absolute value of
an entry (module `Langlands.BaseChange.GeneralLinearSchwartzWeights`). For a matrix `A` and a
vector `v`, `cyclicBasisMatrix A v` (module `Langlands.BaseChange.RegularCyclicBasis`) is the
matrix with columns `v, A v, …, A^(n-1) v`.

## Results

### Determinants

- `residueNormalizedAbsoluteValue_det_le_pow`: if every entry of an `m × m` matrix has absolute
  value at most `C ≥ 0`, then `|det A| ≤ C^m`. Each term of the Leibniz expansion is a product of
  `m` entries up to sign; apply the ultrametric bound `residueNormalizedAbsoluteValue_sum_le`.
- `residueNormalizedAbsoluteValue_inv_apply_le`: if every entry of `A` has absolute value at most
  `C ≥ 1`, every entry of `A⁻¹` has absolute value at most `|det A|⁻¹ C^m`. Here `A⁻¹` is
  `(det A)⁻¹` times the adjugate, and the adjugate's entries are determinants of matrices whose
  entries are entries of `A`, `0` or `1`. The bound is trivially true when `det A = 0`, since
  `A⁻¹ = 0`.

### Cyclic vectors

- `cyclicBasisMatrix_conj`: for `g, x ∈ GL_n(K)` over a field `K` and a vector `v`,
  `cyclicBasisMatrix (g x g⁻¹) (g v) = g · cyclicBasisMatrix x v`, because
  `(g x g⁻¹)^j (g v) = g (x^j v)`.
- `isUnit_cyclicBasisMatrix_of_irreducible`: if the characteristic polynomial `χ` of `A` is
  irreducible, every nonzero `v` is a cyclic vector, that is, `cyclicBasisMatrix A v` is
  invertible. Otherwise a nonzero `c` with `cyclicBasisMatrix A v · c = 0` gives a nonzero
  polynomial `p` of degree `< n`, the element of `degreeLT` with coefficients `c`, with
  `p(A) v = 0`. Since `χ` is irreducible of degree `n`, it does not divide `p`, so `χ` and `p`
  are coprime. Bezout's identity `a χ + b p = 1` and Cayley–Hamilton `χ(A) = 0` give
  `b(A) p(A) = 1`, so `v = b(A) p(A) v = 0`.

### Compactness and continuity

- `isCompact_generalLinear_entry_le`: for every real `M`, the elements `g ∈ GL_n(F)` such that
  every entry of `g` and of `g⁻¹` has absolute value at most `M` form a compact set. The map
  `g ↦ (g, g⁻¹)` is a closed embedding of the units into `Mat × Matᵐᵒᵖ`
  (`Units.isClosedEmbedding_embedProduct`), and the closed balls of `F` are compact
  (`LocalField.isCompact_residueNormalizedAbsoluteValue_le`).
- `continuous_generalLinear_charpoly_coeff`: each coefficient of the characteristic polynomial is
  continuous on `GL_n(F)`. The coefficient is an integer polynomial in the entries, by Mathlib's
  universal characteristic polynomial `Matrix.charpoly.univ`.
- `continuous_cyclicBasisMatrix`: `cyclicBasisMatrix A v` is continuous in `(A, v)`.

### The compactness lemma

`exists_isCompact_conj_entry_le`: let `0 < n`, let `C ⊆ GL_n(F)` be compact with every element
having an irreducible characteristic polynomial, and let `M` be real. There is a compact
`Q ⊆ GL_n(F)` such that the following holds for all `g ∈ GL_n(F)` and `x ∈ C`. If every entry of
`g x g⁻¹` and of `(g x g⁻¹)⁻¹` has absolute value at most `M`, then `g z ∈ Q` for some central
`z`.

Proof. Put `v₀ = e₀` and let `D` be the set of `y` with entries of `y` and `y⁻¹` bounded by `M` and
with the characteristic polynomial of some `x ∈ C`. The set `D` is compact: it is a closed subset
of the compact set of `isCompact_generalLinear_entry_le`. Closedness holds because the coefficient
map to `F^(n+1)` is continuous and the image of `C` is compact. Let `S` be the compact set of
vectors whose entries have absolute value at most `1`, with at least one equal to `1`. On the
compact sets `{(x, v₀) : x ∈ C}` and `D × S` the cyclic basis matrix is invertible, by
`isUnit_cyclicBasisMatrix_of_irreducible`. Continuity therefore bounds its entries above and its
determinant away from `0`, so the entries of its inverse are bounded too. Let `B₁` and `B₂` be the
resulting bounds.

Given `g` and `x ∈ C` with `y = g x g⁻¹ ∈ D`, let `u = g v₀` and let `c` be an entry of `u` of
largest absolute value. Put `g' = g z` with `z` the scalar `c⁻¹`. Then `g' x g'⁻¹ = y`, and
`w = g' v₀ = c⁻¹ u` lies in `S`. By `cyclicBasisMatrix_conj`,
`cyclicBasisMatrix y w = g' · cyclicBasisMatrix x v₀`. Hence
`g' = cyclicBasisMatrix y w · (cyclicBasisMatrix x v₀)⁻¹` and
`g'⁻¹ = cyclicBasisMatrix x v₀ · (cyclicBasisMatrix y w)⁻¹`. The ultrametric bound for products
(`entryNorm_mul_le`) bounds all entries of `g'` and `g'⁻¹` by `B₁ B₂`. Take
`Q = {h : the entries of h and h⁻¹ are at most B₁ B₂ in absolute value}`.

## Source

The lemma is a form for `GL_n` of Harish-Chandra's compactness lemma. Kottwitz states a Lie
algebra version as Lemma 15.1 of *Harmonic analysis on reductive p-adic groups and Lie algebras*,
in Arthur, Ellwood and Kottwitz (eds.), *Harmonic Analysis, the Trace Formula, and Shimura
Varieties*, Clay Mathematics Proceedings 4 (2005), §15.1, printed p. 457 (PDF p. 469), Literature
ID `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`. He calls it a slight generalization of
Lemma 25 of Harish-Chandra's *Harmonic analysis on reductive p-adic groups* (notes by G. van Dijk,
Lecture Notes in Mathematics 162, 1970). In Kottwitz's setting `H ⊆ G` is a connected reductive
subgroup containing a maximal torus `T`, and `π_H : h → A_H` is the quotient of the Lie algebra `h`
by the adjoint action. §14.5 (printed pp. 455–456) defines the open subvariety `A′_H` of `A_H`,
the image of the elements `X` of `t` with `α(X) ≠ 0` for every root `α` of `G` that is not a root
of `H`, and the open subvariety `h′ = π_H⁻¹(A′_H)` of `h`. Let `ω_g` be a compact subset of `g`
and `ω_H` a compact subset of `A′_H(F)`. Lemma 15.1 says that the cosets `gH` such that
`g X g⁻¹ ∈ ω_g` for some `X ∈ π_H⁻¹(ω_H)` form a relatively compact subset of `G(F) / H(F)`.
Kottwitz's proof uses the closed immersion `G ×^H h′ → g × A′_H` of his Lemma 14.1. The
restriction to `A′_H` matters: the elements of `h` lying over the whole of `A_H(F)` would also
include `X = 0`, which every coset conjugates into any compact set containing `0`. The proof here is an elementary argument for the group
`GL_n` through cyclic vectors. It uses only the irreducibility of the characteristic polynomials,
and the compact set `C` plays the role of `ω_H`.
