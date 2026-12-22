# Arthur's measures on the same-Levi quotients of quasi-split unitary groups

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
treat `U_n` together with the orthogonal and symplectic groups and use the same convention:
for an `F`-splitting `(B°, T°, {X_α}_α)` and a subgroup `N` of `U` stable under `T°`, "the
Haar measure on N determined by {X_α}_α and the self-dual Haar measure on F with respect to
ψ_F".

## Contents

Namespace `Langlands.Endoscopy.GenericIntertwining.UnitaryArthurMeasure`, for a quadratic
extension `E/F` of `p`-adic fields with conjugation `σ = QuasiSplitUnitary.conjugation F E`
and the unitary group `QuasiSplitUnitary.points F E b n` of size `N = size b n` (`2n` or
`2n + 1`), the matrices `g ∈ GL_N(E)` with `gᵀ J σ(g) = J` for the signed antidiagonal
`J = Shimura.KottwitzDual.signedAntidiagonal N E`, `J_{k k'} = (-1)^k` with `k' = N - 1 - k`:

- `traceZero F E`: a nonzero `δ ∈ E` with `σ δ = -δ`, chosen by `Classical.epsilon`. Such
  elements exist (`σ ≠ 1`), and `1, δ` is an `F`-basis of `E` because the characteristic is
  `0`.
- `skew A = A - Jᵀ σ(A)ᵀ J`, which lies in the Lie algebra `{X | Xᵀ J + J σ(X) = 0}` of the
  unitary group (using `J⁻¹ = Jᵀ` and `Jᵀ = (-1)^{N-1} J`). On multiples of matrix units,
  `skew (a E_{kl}) = a E_{kl} - (-1)^{k+l} σ(a) E_{l'k'}`.
- `roots b n`: the positions `(k, l)` with `k ≠ l` and `k + l + 1 ≤ N`. The positions
  `(k, l)` and `(l', k')` support the same root space of the diagonal torus, and
  `k + l + 1 ≤ N` keeps exactly one of them; on the antidiagonal `l = k'` the two coincide.
- `rootVector q e`: `skew (E_q)` for `e = false` and `skew (δ E_q)` for `e = true`, multiplied
  by `1/2` on the antidiagonal; `factor q e` and the families `rootVectors`, `factors`
  indexed by `roots b n × Bool` (described below).

and, in `Langlands.Endoscopy.GenericIntertwining`,

- `unitaryArthurMeasure F E b n μF Q Q'`, for a measure `μF` in
  `LocalFactor.PadicAbelian.SelfDualHaar` (Haar measures on `F` self-dual with respect to
  `ψ`) and `Q, Q' : LeviParabolic M`: the measure `arthurMeasure` of the module
  `Langlands.Endoscopy.GenericIntertwining.ArthurMeasure` for the family `rootVectors F E b n`,
  the measure `μF` and the factors `factors F E b n`. It is the Borel measure on
  `WeylQuotient Q.N Q'.N 1` that is the product of the factors of the moving indices times
  the image of `⊗ μF` on `F^{movingRoots}` under `t ↦ cosetOf (expMat (∑_i t_i X_i))`, where
  `movingRoots` are the indices whose root group `t ↦ expMat (t • X_i)`, `t ∈ F`, lies in
  `Q'.N` and not in `Q.N`.

## The Chevalley basis of the splitting

Over `E`, the map `g ↦ g` identifies the unitary group with `GL_N`, and `X ⊗ a ↦ a X`
identifies its Lie algebra tensored with `E` with `gl_N(E)`. The Galois action on `gl_N(E)`
for the `F`-structure of the unitary group is `τ (Y) = -Jᵀ σ(Y)ᵀ J`, so
`τ (a E_{kl}) = -(-1)^{k+l} σ(a) E_{l'k'}`. In particular `τ (E_{k,k+1}) = E_{N-2-k, N-1-k}`:
the splitting of the diagonal torus and the upper triangular Borel subgroup with simple root
vectors `E_{k,k+1}`, the type `A` splitting of the frame `ClassicalTits.Unitary.frame`, is
`Γ`-stable, hence an `F`-splitting. Its Chevalley basis is `{E_{kl}}_{k ≠ l}`, up to signs.

The `F`-points of the root space of a position `q = (k, l)` off the antidiagonal are the
matrices `skew (a E_q)`, `a ∈ E`, with coordinates `Y_q = a` and
`Y_{l'k'} = -(-1)^{k+l} σ(a)` in the Chevalley basis. With `a = t_0 + t_1 δ` the coordinate
change `(t_0, t_1) ↦ (Y_q, Y_{l'k'})` has determinant `± 2δ`. On the antidiagonal
`q = (k, k')` the `F`-points are `a E_q` with `a = (-1)^N σ(a)`: `a ∈ F` for `N` even, and
`a ∈ F δ` for `N` odd. The root vectors are thus

- off the antidiagonal: `skew (E_q)` and `skew (δ E_q)`, an `F`-basis of the root space;
- on the antidiagonal: `E_q` (`e = false`) when `N` is even and `δ E_q` (`e = true`) when `N`
  is odd; the other vector of the pair is `0`, its root group is trivial and it never
  belongs to `movingRoots`.

Their relative roots are: `e_i - e_j` and `±(e_i + e_j)` off the antidiagonal (root spaces
of dimension `2` over `F`), `±2e_i` on the antidiagonal (dimension `1`) and, for `N` odd,
`±e_i` at the positions in the middle row and column (dimension `2`). These root vectors
were checked by an exact computation over `ℚ(√D)` for `D = -1, 2, -3` and `N ≤ 6`: they lie
in the Lie algebra, have the stated coordinates, the positions of `roots` partition the
off-diagonal positions into the root spaces, and `expMat` of an upper triangular
combination lies in the unitary group.

## The measures on the non-split root spaces

On the `F`-points the top form `∧ dY_{kl}` of the Chevalley basis takes values in `F` or in
`F δ`. Its absolute value is taken with the absolute value of `E` extending that of `F`,
`|x| = |x|_E^{1/2}` with `|·|_E` the normalized absolute value of `E`
(`(PadicField.canonicalTopologicalData E).normalizedAbsHom`, equal to `|N_{E/F} x|_F`). The
factors record the Jacobians:

- off the antidiagonal, `factor = |2δ|_E^{1/4}` for both vectors, so each root space carries
  `|2δ|_E^{1/2} μF ⊗ μF` in the coordinates `a = t_0 + t_1 δ`. This is the measure on `E`
  that is self-dual with respect to `ψ ∘ Tr_{E/F}` when `μF` is self-dual with respect to
  `ψ` (the trace form has Gram determinant `4 δ²` in the basis `1, δ`), the usual measure
  on the root groups `Res_{E/F} G_a`;
- on the antidiagonal, `factor = |δ|_E^{1/2}` for `e = true` (the coordinate is `Y_q = t δ`)
  and `1` for `e = false` (the coordinate is `Y_q = t`).

These measures do not depend on the choice of `δ`: the first is the self-dual measure of `E`,
and replacing `δ` by `c δ` with `c ∈ F^×` multiplies the coordinate `t` by `c⁻¹` and the
factor by `|c|`.

The odd unitary groups have non-reduced relative roots: the root group of `e_i` has the Lie
algebra `g_{e_i} ⊕ g_{2e_i}` and is not abelian. No separate treatment is needed, because
`arthurMeasure` exponentiates the whole sum `∑ t_i X_i`, which runs over a basis of the Lie
algebra of `N_{Q'} ∩ N_{\bar Q}`.

## Why the order of the roots does not matter

For `Q, Q'` with the same Levi factor `M` containing the diagonal torus, the indices of
`ArthurMeasure.movingRoots F X Q.N Q'.N` are those of the root spaces of
`N_{Q'} ∩ N_{\bar Q}`, so `⊕ F X_i` is the nilpotent Lie algebra of this group and `expMat`
maps it bijectively onto it; the group maps homeomorphically onto
`(N_Q ∩ N_{Q'}) \ N_{Q'}`. The image of the scaled product measure under `expMat` is the Haar
measure of `N_{Q'} ∩ N_{\bar Q}` attached to the absolute value of the top form
`∧ dY_{kl}` of the Chevalley basis. For any ordering of the root spaces, the map from the
coordinates of a product of root group elements to the logarithm of the product is
triangular for the height filtration with identity linear part, so it has Jacobian `1`. The
definition involves no order.

## Conventions

- The measure `μF` is a parameter. The subtype `SelfDualHaar` does not assert that a
  self-dual measure exists, and neither does this file.
- For pairs `Q, Q'` that are not conjugate to standard parabolics with Levi factor `M`, the
  definition still gives a measure, which carries no meaning.
- For `Q = Q'` the set `movingRoots` is empty and the measure is the Dirac mass at the unique
  point of `(N_Q ∩ N_Q) \ N_Q`.
