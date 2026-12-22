# Arthur's measures on the same-Levi quotients of `Sp_{2n}` and `SO_{2n+1}`

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 82: "The standard splitting on the
quasisplit group G determines a Chevalley basis, and hence an invariant F-valued
differential form of highest degree on the quotient (2.3.7). Its absolute value, together
with the Haar measure on F that is self-dual with respect to ψ_F, then determines an
invariant measure on (2.3.7)." The quotient (2.3.7) is `N_{P'} ∩ N_P \ N_{P'}`, the domain of
the unnormalized intertwining integral `J_{P'|P}`.

H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.2, p. 17,
use the same convention: for a subgroup `N` of `U` stable under the torus, "the Haar measure
on N determined by {X_α}_α and the self-dual Haar measure on F with respect to ψ_F".

## Contents

Namespace `Langlands.Endoscopy.GenericIntertwining.SplitBCArthurMeasure`, for the matrix
model `SplitBC.points b n K` (the isometries of the antidiagonal form `J = SplitBC.gram b n K`,
`J_{i i'} = ε_i` with `i' = rev i`; `ε_i = -1` for `i ≥ n` in the symplectic case and `1`
otherwise):

- `skew A = A - Jᵀ Aᵀ J`, which lies in the Lie algebra `{X | Xᵀ J + J X = 0}`. On matrix
  units, `skew (E_{ij}) = E_{ij} - ε_i ε_j E_{j'i'}`.
- `roots b n`: the positions `(i, j)` with `i ≠ j` and `i + j + 1 ≤ size b n`, the
  antidiagonal `i + j + 1 = size b n` removed for `SO_{2n+1}`. The positions `(i, j)` and
  `(j', i')` give the same root space of the diagonal torus, and `i + j + 1 ≤ size b n`
  keeps exactly one of them, so `roots b n` has one element for each root (`2n²` of them in
  both families).
- `latticeExp`, `scale` and `rootVector q = scale q • skew (E_q)`: the Chevalley root
  vectors `X_α` (described below).

and, in `Langlands.Endoscopy.GenericIntertwining`,

- `splitBCArthurMeasure F b n μF Q Q'`, for a `p`-adic field `F`, a measure `μF` in
  `LocalFactor.PadicAbelian.SelfDualHaar` (Haar measures on `F` self-dual with respect to
  `ψ`) and `Q, Q' : LeviParabolic M`: the measure `arthurMeasure` of the module
  `Langlands.Endoscopy.GenericIntertwining.ArthurMeasure` for the family
  `q ↦ rootVector b n F q` indexed by `roots b n`, the measure `μF` and all factors `1`.
  It is the Borel measure on `WeylQuotient Q.N Q'.N 1` that is the image of the product
  measure `⊗_{α} μF` on `F^{movingRoots}` under `t ↦ cosetOf (expMat (∑_α t_α X_α))`, where
  `movingRoots` are the `q ∈ roots b n` whose root group `t ↦ expMat (t • X_q)` lies in
  `Q'.N` and not in `Q.N`, `expMat` is the exponential of a nilpotent matrix and `cosetOf A`
  is the class of the element of `Q'.N` with matrix `A`.

## The Chevalley basis of the splitting

At the simple positions `(i, i + 1)`, `rootVector` is the root vector `SplitBC.rootVector`
of the splitting of AGIKMS §A.3 (with the reflected entry omitted for the long simple root
`2e_n` of `Sp_{2n}`, where `skew (E_{n,n+1}) = 2 E_{n,n+1}` and `scale = 1/2`). The other
vectors are the elements of the Chevalley basis extending these simple root vectors
(determined up to sign), with the opposite simple root vectors of
`ClassicalTits.Simple.opposite`, so that `[X_α, X_{-α}]` is the coroot of `α`. They are
the generators of the root spaces in the endomorphisms of the lattice
`L = ⊕_i 2^{latticeExp i} O`: `c E_{ij}` preserves `L` exactly when
`c ∈ 2^{latticeExp i - latticeExp j} O`. The lattice is `O^{2n}` for `Sp_{2n}`, so that
`X_α = skew (E_{ij})` off the antidiagonal and `X_{2e_i} = E_{i i'}`. For `SO_{2n+1}` it is
`O^n ⊕ O ⊕ 2 O^n`, and with positions numbered from `1` and middle position `n + 1`,

- `X_{e_i - e_j} = E_{ij} - E_{j'i'}` and `X_{e_i} = E_{i,n+1} - E_{n+1,i'}` (factor `1`),
- `X_{e_i + e_j} = (E_{ij'} - E_{ji'}) / 2`,
- `X_{-e_i} = 2 (E_{n+1,i} - E_{i',n+1})` and `X_{-e_i - e_j} = 2 (E_{j'i} - E_{i'j})`,

as forced by `[X_{e_n}, X_{-e_n}] = H_{e_n}` (coroot `2e_n`) and by
`[X_{e_j}, X_{e_i}] = ± 2 X_{e_i + e_j}`. The factors are powers of `2`, so they matter only
for `p = 2`. The set `{± X_α}` is stable under conjugation by the pinned simple reflections
`ClassicalTits.Simple.pinned` of the same splitting (Tits); this was also checked by exact
rational matrix computation for `n ≤ 4` in both families.

## Why the order of the roots does not matter

For `Q, Q'` with the same Levi factor `M` containing the diagonal torus, the roots of
`ArthurMeasure.movingRoots F X Q.N Q'.N` are those of `N_{Q'} ∩ N_{\bar Q}`, a closed set of roots, so
`⊕_α F X_α` is a nilpotent Lie subalgebra and `expMat` maps it bijectively onto the group
`N_{Q'} ∩ N_{\bar Q}`, which maps homeomorphically onto `(N_Q ∩ N_{Q'}) \ N_{Q'}`. The image
of `⊗_α μF` under `expMat` is the Haar measure of `N_{Q'} ∩ N_{\bar Q}` attached to the top
form `∧_α X_α^*`. For any ordering `α_1, …, α_k`, the map
`(t_1, …, t_k) ↦ log (∏_j exp (t_j X_{α_j}))` is triangular for the height filtration with
identity linear part, so it has Jacobian `1`: the measure is also the image of `⊗_α μF`
under the product of the root groups in any order, the measure that Arthur's top form
defines. No order of the roots enters the definition.

## Conventions

- The measure `μF` is a parameter. The subtype `SelfDualHaar` does not assert that a
  self-dual measure exists, and neither does this file.
- For pairs `Q, Q'` that are not conjugate to standard parabolics with Levi factor `M`, the
  definition still gives a measure, which carries no meaning.
- For `Q = Q'` the set `movingRoots` is empty and the measure is the Dirac mass at the unique
  point of `(N_Q ∩ N_Q) \ N_Q`.
