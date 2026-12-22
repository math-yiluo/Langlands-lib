# Density of the rational points of a torus at the archimedean places

`Langlands.Global.TorusInfiniteDensityStatement` is a Prop-valued definition. The module states
it and proves nothing.

## Statement

Let `F : Type` be a number field and `T : GroupScheme (Spec (CommRingCat.of F))` a group scheme
over `F` with `[IsAffine T.X.left]` and `IsTorus T`. Then the map

```text
fun d : RationalGroupPoints F T => AdelicGroupPoints.infinite F T (AdelicGroupPoints.rational F T d)
```

has dense range. In words: the group $T(F)$ of rational points is dense in
$T(F_\infty) = T\bigl(\prod_{v\mid\infty} F_v\bigr)$, the points of $T$ with values in the product
of the archimedean completions of $F$.

The ingredients are existing declarations.

- `RationalGroupPoints F T` (module `Langlands.Global.AdelicGroupPoints`) is the group of
  $F$-points of $T$, and `AdelicGroupPoints.rational F T` is the homomorphism $T(F)\to T(\mathbb A_F)$
  induced by the diagonal embedding $F\to\mathbb A_F$.
- `AdelicGroupPoints.infinite F T` is the continuous homomorphism
  $T(\mathbb A_F)\to T(F_\infty)$ induced by the projection of the adele ring onto the infinite adele
  ring `InfiniteAdeleRing F` $=\prod_{v\mid\infty}F_v$. Its target
  `InfiniteAdelicGroupPoints F T` carries the point topology of the Library, the coarsest topology
  for which the evaluations of the coordinate functions of $T$ are continuous; for an affine group
  of finite type this is the topology of $T(F_\infty)$ as a closed subset of some $F_\infty^n$.
- `IsTorus T` (module `Langlands.GroupScheme.Torus.Lattice`) is the Library's torus predicate:
  $T$ becomes a split torus after base change to some field extension of $F$ (Milne 12.14).

## Mathematical origin

This is real approximation for tori over a number field. Milne, *Algebraic Groups* (2017),
Theorem 25.70, printed p. 564 (registered source `milne-2017-algebraic-groups`), states: "For every
connected group variety G over Q, the group G(Q) is dense in G(R)." The statement over $F$ is the
case $G = \operatorname{Res}_{F/\mathbb Q}T$ of that theorem: the Weil restriction of a torus is a
connected group variety over $\mathbb Q$, its rational points are $T(F)$ and its real points are
$T(F\otimes_{\mathbb Q}\mathbb R) = T(F_\infty)$, compatibly with the topologies. The Library
proves the case $F=\mathbb Q$ as `Langlands.Global.AdelicGroupPoints.denseRange_infinite_rational_of_isTorus`
(module `Langlands.Global.AdelicTorusOpenImage`).

In the proof of Theorem 6.6 of Kottwitz, *Stable trace formula: elliptic singular terms* (1986),
printed p. 384 (registered source `kottwitz-1986-elliptic-singular-terms`), the density of the
rational points of the cocenter $D=G/G_{\mathrm{der}}$ in its real points is used in the form
"Since D(Q) is dense in D(R), it maps onto D(R)/N_{C/R}D(C)".
