# A finite-kernel criterion through the torsion of a semiabelian group

`Langlands.AbelianScheme.SemiabelianTorsionImageFiniteKernelStatement` says
the following. Let `ψ : G ⟶ G'` be a homomorphism from a smooth group of
dimension `d` to a semiabelian group over an algebraically closed field, and
let `ε` be an endomorphism of `G'`. If `ε` maps every point of `ℓ`-power order
of `G'` into the image of the points of `G` under `ψ`, for a prime `ℓ`
different from the characteristic, and the image of `ε` has dimension at
least `d`, then `ψ` has finite kernel. The module states the proposition and
does not prove it.

## Statement

For every universe `u`, take the following data.

- An algebraically closed field `k` (`IsAlgClosed k`) and a natural number `ℓ`
  with `Fact ℓ.Prime` and `(ℓ : k) ≠ 0`.
- Commutative group schemes `G` and `G'` over `Spec k` and a natural number
  `d`, such that `G` is smooth of relative dimension `d`
  (`SmoothOfRelativeDimension d G.X.hom`) and quasi-compact over `k`
  (`QuasiCompact G.X.hom`), so that `G` is a smooth algebraic group of
  dimension `d`, and such that `Nonempty (SplitSemiabelianPresentation G')`
  (from `Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`):
  `G'` is an extension of an abelian variety by a split torus, the torus
  being the scheme-theoretic kernel of a smooth surjective homomorphism onto
  the abelian variety.
- Homomorphisms `ψ : G ⟶ G'` and `ε : G' ⟶ G'`.
- The torsion hypothesis: for every `k`-point
  `x : Over.mk (𝟙 (Spec k)) ⟶ G'.toGrp.X` and every `m` with
  `x ^ (ℓ ^ m) = 1` (the group law written multiplicatively,
  `open scoped CategoryTheory.MonObj`), there is a `k`-point `y` of `G` with
  `y ≫ (CommGroupScheme.groupHom ψ).hom.hom =
  x ≫ (CommGroupScheme.groupHom ε).hom.hom`, that is, `ψ(y) = ε(x)`.
- The dimension hypothesis: `(d : WithBot ℕ∞) ≤ topologicalKrullDim (Set.range
  (CommGroupScheme.groupHom ε).hom.hom.left.base)`, the Krull dimension of the
  image of the underlying continuous map of `ε` with the subspace topology.

The conclusion: `IsFinite (CommGroupScheme.kernel ψ).X.hom`, the
scheme-theoretic kernel of `ψ` is finite over `k`.

The group `G` need not be connected.

## Why it holds

The module contains no proof; the following argument (step 4 of the
argument on the page of `StrictHenselianIsogenyFactorFiniteKernelStatement`)
shows why the statement holds.

1. *Density.* The points of `ℓ`-power order are dense in `G'`. Their
   closure is a closed subgroup `H`. It contains the torus `T`, since the
   `ℓ`-power roots of unity are dense in `G_m`. Its image `H/T` in the
   abelian quotient `B = G'/T` is a closed subgroup containing the
   `ℓ`-power torsion of `B` (a point of `B[ℓ^n]` lifts to `G'[ℓ^n]` because
   `T` is divisible). As `B[ℓ^n]` has `ℓ^{2n dim B}` points while a closed
   subgroup of `B` of smaller dimension has at most a bounded multiple of
   `ℓ^{2n (dim B - 1)}` points of order dividing `ℓ^n`, `H/T = B`, and
   `H = G'`.
2. *Inclusion of images.* The image `ψ(G)` is closed, `G` being of finite
   type over `k`. The map `ε` is continuous, so it maps the closure of the
   `ℓ`-power torsion of `G'`, which is `G'`, into the closure of the image
   of that torsion, which lies in `ψ(G)` by the torsion hypothesis. Hence
   the image of `ε` lies in `ψ(G)`, and `dim ψ(G) ≥ dim ε(G') ≥ d`.
3. *Finite kernel.* For a homomorphism of algebraic groups,
   `dim G = dim ker ψ + dim ψ(G)`, so `dim ker ψ ≤ d - d = 0`. A group scheme
   of finite type over a field of dimension zero is finite.

## Sources

The statement is a derived one: it is step 4 of the argument on the page of
`StrictHenselianIsogenyFactorFiniteKernelStatement`
(`Langlands/AbelianScheme/StrictHenselianIsogenyFactorFiniteKernelStatement.md`),
after Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §7.4,
proof of Proposition 3 (printed p. 183; PDF p. 190): over a separably closed
field, the points of finite order prime to the characteristic are dense in
each connected subgroup of a semiabelian group, and a homomorphism injective
on them has finite kernel. For homomorphisms of smooth group schemes of
finite type over a field of the same dimension, finiteness of the kernel is
equivalent to surjectivity on identity components (§7.3, Lemma 1, printed
p. 178; PDF p. 185).
