# Archimedean classical parameters as dual cocycles and their adjoint matrix models

The module `Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointParameter`
uses the continuous cocycle underlying a representative of an L-parameter of
a standard Levi of a quasi-split classical group over `ℝ` or `ℂ`. The statement
applies to every such cocycle, even without admissibility. Its adjoint action on
the dual Lie algebra gives the data `ClassicalMatrix.Model` of
`Langlands.Endoscopy.GenericIntertwining.ClassicalMatrixParameter`, with the
torus identified on the signed central blocks by determinants of the
`GL`-block Weil representations. This file contains definitions and the
statement `ClassicalAdjointParameterStatement`. It does not prove the statement.

The source is Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§§1.1–1.3 (the groups, their L-groups and the even orthogonal convention) and
Appendix A.6 (pp. 151–156), where the archimedean normalizing factors are
compared: there the Levi component `m(u)` of the parameter at the element `u` of
the Weil group is conjugated in the dual Levi into the standard Borel subgroup
("we may assume `m(u) ∈ T̂`" for semisimple `m(u)`, p. 155), so that the adjoint
weight spaces of the dual Lie algebra become matrix root spaces.

## Dual coordinates

For a `Kind` `k` and rank `n` the roots of the dual group are the coroots
`positive k n`, so the dual group is `GL n`, `Sp 2n`, `SO (2n+1)` or `SO 2n`
for `k = linear, odd, symplectic, even`; its standard representation has
dimension `size k n = (Kind.dual k).dim n`.

* `weight k n a` is the weight of the standard coordinate `a` on the diagonal
  torus, as an element of `Lattice n`: `axis a` for `a < n`, `-axis (rev a)` when
  `rev a < n`, and `0` on the middle coordinate of `SO (2n+1)`. The matrix entry
  `(a, b)` has weight `weight a - weight b`.
* `gram k n` is the antidiagonal Gram matrix of the standard form: entries `1`
  at `(a, rev a)`, except `-1` in the last `n` rows for `Sp 2n`.
* `lie k n` is the dual Lie algebra: all matrices for `k = linear`, otherwise
  the `X` with `Xᵀ J + J X = 0` for `J = gram k n`.
* `group k n` is the connected dual group: all of `GL n` for `k = linear`,
  otherwise the `g` with `gᵀ J g = J` and `det g = 1`.

With these choices the upper triangular matrices of `group k n` form a Borel
subgroup containing the diagonal torus, whose positive roots are
`positive k n`.

## Forms and diagram automorphisms

`Twist` lists the three quasi-split forms of `ClassicalFold.Form`, and
`Twist.Fits t L` says that the Galois action `L.galois` of the Levi is the one
of the form: trivial (`split`, including all complex groups), the sign change of
the last coordinate for the nonsplit even orthogonal groups (`orthogonal`), or
`x ↦ (i ↦ -x (rev i))` for unitary groups (`unitary`, with `k = linear`).

The pinned diagram automorphism of the dual group by which the nontrivial
element of `Gal(ℂ/ℝ)` acts in the L-group is

* `split`: the identity;
* `orthogonal`: conjugation by the exchange `middle k n` of the two middle
  coordinates `n - 1` and `n` of `SO 2n`, which acts on the torus by the sign
  change of the last coordinate;
* `unitary`: `g ↦ J (g⁻¹)ᵀ J⁻¹` with `J = unitaryGram m`, the antidiagonal
  matrix with entries `(-1)^a` at `(a, rev a)`; then `J⁻¹ = (-1)^(m-1) J`, which
  is how `twistGroup` writes the inverse. It acts on the torus by
  `axis i ↦ -axis (rev i)`.

`twistGroup t` is this automorphism on matrices and `twistLie t` its
differential; for `unitary` it is `PinnedRoot.unitary`,
`X ↦ -J Xᵀ J⁻¹`, entrywise `-(-1)^(i+j) X (rev j) (rev i)`, the action used by
`PinnedRoot.UnitaryModel`; for `orthogonal` it is the entry permutation used by
`PinnedRoot.OrthogonalModel` after indexing the coordinates `a < n` and
`rev a` by `(false, a)` and `(true, a)`.

## Parameters

`Parameter L t η` consists of a continuous map `toFun : G → GL (size k n)`
with values in `group k n` that are block diagonal for the restricted weights
`restrict L (weight k n a)` (that is, in the dual Levi of `L`), satisfying the
cocycle identity

`φ (g h) = φ g · (φ h if η g = 1, twistGroup t (φ h) otherwise)`.

With `G` the Weil group and `η` its character with kernel the Weil group of
`ℂ` (the component character `ArchimedeanClassical.component` over `ℝ`, the
trivial character over `ℂ`), take the corresponding pinned action of `W = G`
on `M̂`. The cocycle law is precisely the condition that `g ↦ (φ g, g)` be a
homomorphism. Thus these cocycles correspond to continuous homomorphic
sections of the L-group projection `M̂ ⋊ W → W`. Over `ℂ` the action is trivial
and the cocycle is a continuous homomorphism `ℂˣ → M̂`.

Every admissible archimedean L-parameter representative gives such a section.
The definition omits admissibility, in particular the condition that individual
Weil values on the general linear blocks be semisimple. For example, on a
`GL₂` block over `ℂ`, `z ↦ I + log |z| E₁₂` is a continuous homomorphism
because `E₁₂² = 0`, but its value at `2` is nontrivial unipotent. The intended
inputs are bounded admissible parameters and their split twists. See
AGIKMS §1.5, pp. 19–20 for the parameter conditions and §1.7, p. 25 for
the twists.

* `Parameter.Bounded` says the values have compact closure in `GL`, the
  boundedness condition for tempered parameters.
* `twistDiagonal L χ g` is the diagonal matrix with entries
  `χ (restrict L (weight a)) g`. The twisting hypothesis compares two
  cocycles related by multiplication by this diagonal matrix. This includes
  the split twists by unramified characters of the split centre.
* `adjoint φ g X = φ g · θ_g X · (φ g)⁻¹`, with `θ_g = twistLie t` when
  `η g ≠ 1` and the identity otherwise, is the adjoint action of the section
  on the dual Lie algebra.
* `Block L i` are the coordinates whose restricted weight is that of `axis i`,
  and `Parameter.blockMatrix φ i g` the corresponding block of `φ g`. For a
  coordinate `i` of a `GL` block of the Levi it is the standard Weil
  representation of that `GL` block, restricted along the Weil group of `ℂ` in
  the unitary case.

## The statement

In `ClassicalAdjointParameterStatement`, let `L` be a standard Levi, `t` a
form fitting `L`, `η` a character with `η ^ 2 = 1`, `φ : Parameter L t η` any
continuous cocycle as above, `P`
a path whose first set of weights lies in `positiveWeights L`, and `w ∈ G`.
Then there are

* a continuous representation `V` of `G` with a linear isomorphism
  `ι : V ≃ lie k n` carrying its action to `adjoint φ`;
* if `φ` is the twist of a bounded cocycle by `twistDiagonal L χ`, every `g`
  with `η g = 1` acts on `V` semisimply (this is the hypothesis for block
  presentations of the weight representations, which are restrictions of `V`);
* for `A` the pair with zero monodromy on `V` and `R = ι` followed by the
  inclusion into matrices, a torus `τ`, a model
  `M : ClassicalMatrix.Model L P w η R (weight k n) τ` and an element `h` of the
  dual group that is block diagonal for the restricted weights (an element of the
  dual Levi) such that `M.read` is conjugation by `h⁻¹`,
  `M.U = h⁻¹ · φ w · h` (upper triangular, with diagonal `τ ∘ weight`), and the
  diagram action `M.diagram.ρ` is `twistLie t` exactly where `η ≠ 1`;
* for every coordinate `i` with `CentralBlocks.coord L i ≠ 0`:
  * if `t ≠ unitary`, a continuous representation `B` of `G` realized by
    `g ↦ blockMatrix φ i g` with
    `τ (CentralBlocks.block L i) = det B (w)`;
  * if `t = unitary` and `η w ≠ 1`, for every continuous homomorphism
    `j : H → G` into the kernel of `η` and `u` with `j u = w * w`, a continuous
    representation `B` of `H` realized by `x ↦ blockMatrix φ i (j x)` with
    `τ (CentralBlocks.block L i) = det B (u)`.

Over `ℝ` one takes `G = RealWeil`, `w = RealWeil.j`, `η` the component
character, and in the unitary case `j = RealWeil.ofComplex`, `u = -1`, since
`j * j = ofComplex (-1)`; over `ℂ`, `G = ComplexWeil`, `η = 1`, `t = split` and
`w = -1`. These are the inputs of `ArchimedeanClassicalStatement`, reached
through `ClassicalMatrixParameterStatement`.

The determinant identities are the diagonal of `M.U` read on the signed block
cocharacter: for split blocks the coordinates of `Block L i` are those where
`block L i` is `±1`, and the pairing of `a` with `rev a` in the orthogonal and
symplectic groups turns the inverse diagonal entries into the entries on the
negated coordinates. In the unitary case the coordinates where `block L i` is
`-1` form the block of the reversed coordinates, and
`φ (w w) = φ w · twistGroup t (φ w)` has determinant
`det (φ w | Block L i) / det (φ w | rev Block L i)` on `Block L i`.
