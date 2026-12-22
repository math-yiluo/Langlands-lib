# Arthur's measures on same-Levi quotients of matrix groups

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 82: the standard splitting of the
quasisplit group determines a Chevalley basis, hence an invariant `F`-valued differential
form of highest degree on the quotient `N_{P'} ∩ N_P \ N_{P'}` of (2.3.7); its absolute value,
with the Haar measure on `F` that is self-dual with respect to `ψ_F`, determines the
invariant measure used in the unnormalized intertwining integral `J_{P'|P}`.

H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.2, p. 17:
for a subgroup `N` of `U` stable under the torus, "the Haar measure on N determined by
{X_α}_α and the self-dual Haar measure on F with respect to ψ_F".

## Contents

The module works with a group `G : Subgroup (GeneralLinear D L)` of invertible `D × D`
matrices over a field `L`, a field `F` with `L` an `F`-algebra, and a finite family
`X : ι → Matrix (Fin D) (Fin D) L` of root vectors. In the namespace
`Langlands.Endoscopy.GenericIntertwining.ArthurMeasure`:

- `expMat A = ∑_{k < D} A^k / k!`, the exponential of a nilpotent `D × D` matrix.
- `MatrixIn H A`: `A` is the matrix of an element of the subgroup `H` of `G`.
- `movingRoots F X N N'`: the indices `q` whose root group `t ↦ expMat (t • X q)`, `t ∈ F`,
  lies in `N'` and not in `N`.
- `cosetOf A`: the class in `WeylQuotient N N' 1 = (N ∩ N') \ N'` of the element of `N'`
  whose matrix is `A` (there is at most one), and the base point when there is none.

In `Langlands.Endoscopy.GenericIntertwining`:

- `arthurMeasure μF X c Q Q'`, for a measure `μF` on `F`, factors `c : ι → [0, ∞]`, a
  topology on `G` and `Q, Q' : LeviParabolic M`: the Borel measure on
  `WeylQuotient Q.N Q'.N 1` equal to `∏_{α ∈ movingRoots} c α` times the image of the
  product measure `⊗_α μF` on `F^{movingRoots}` under `t ↦ cosetOf (expMat (∑_α t_α X_α))`.

## Intended use

`X` is a Chevalley basis of the root spaces of a maximal torus in the Lie algebra of `G`,
one vector for each root when the root spaces are lines over `F`; a root space of
dimension `2` over `F` (a root of the restricted root system whose root space is a line
over a quadratic extension) contributes an `F`-basis of two vectors. The factors `c` make
the product of copies of `μF` on each root space the measure that the Chevalley basis and
the self-dual measure determine there: they are all `1` when every root space is spanned
over `F` by one vector of the basis, and they correct the measure on the `2`-dimensional
root spaces otherwise. With these choices, and `μF` self-dual with respect to `ψ_F`, the
measure on `(N_Q ∩ N_{Q'}) \ N_{Q'}` is the one of Arthur (2013), §2.3, p. 82.

For `Q, Q'` with the same Levi factor `M` containing the torus, the moving roots are those of
`N_{Q'} ∩ N_{\bar Q}`, a closed set of roots, so `expMat` maps `⊕_α F X_α` bijectively
onto the group `N_{Q'} ∩ N_{\bar Q}`, which maps homeomorphically onto
`(N_Q ∩ N_{Q'}) \ N_{Q'}`. For any ordering of the roots, the map
`(t_α) ↦ log (∏_α exp (t_α X_α))` is triangular for the height filtration with identity
linear part, so it has Jacobian `1`, and no order of the roots enters the definition.

## Conventions

- The measure `μF` is a parameter; nothing here asserts that a self-dual measure exists.
- For pairs `Q, Q'` that are not conjugate to standard parabolics with Levi factor `M`, or
  for a family `X` that is not a Chevalley basis, the definition still gives a measure,
  which carries no meaning.
- For `Q = Q'` the set `movingRoots` is empty, the product of factors is `1` and the measure
  is the Dirac mass at the unique point of `(N_Q ∩ N_Q) \ N_Q`.
- The module defines the measures and proves nothing about them.
