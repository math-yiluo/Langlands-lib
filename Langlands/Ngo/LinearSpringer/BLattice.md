# Lattices over the spectral order

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.6, printed pp. 45–46, treats $G=\mathrm{GL}(r)$. A characteristic
polynomial $P$ over the disc gives the finite flat algebra $B$ over the disc
and its generic fibre $E$. By §3.6.1 the points of the affine Springer fibre are
the *$B$-réseaux* of $E$: the sub-$B$-modules of $E$ that are also lattices
over the disc. The definitions here state these notions with the spectral
algebras of `Langlands.Ngo.LinearSpringer.SpectralOrder`: `B P` is
$K[[t]][x]/(P)$, `E P` is $K((t))[x]/(P)$, and `orderMap P` is the map
$B\to E$ sending the root to the root. In Ngô's application $K$ is the
algebraic closure $\bar k$ of the residue field.

## Definitions

All declarations are in the namespace `Langlands.Ngo.LinearSpringer`.
$P$ is a polynomial over $K[[t]]$.

- `IsBLattice P L` says that the $K[[t]]$-submodule $L$ of $E$ is a lattice in
  Mathlib's sense `Submodule.IsLattice (LaurentSeries K)`, so finitely
  generated and spanning $E$ over $K((t))$, and that $L$ is stable under
  multiplication by `orderMap P b` for every $b\in B$. This is Ngô's notion of
  a $B$-lattice in $E$.
- `orderMultiple P e` is the $K[[t]]$-submodule $B\,e=\{\,\mathrm{orderMap}(b)\,e : b\in B\,\}$ of $E$.
  In §3.6.1 the lattices $B\,e$ with $e$ a unit of $E$ are the points of the
  regular part of the affine Springer fibre. This module only defines the
  submodule and proves nothing about it.
- `orderUnits P` is the image of the unit group of $B$ in the unit group of
  $E$. `SpectralOrderStatement` asserts that the map $B\to E$ is injective
  for $P$ monic; the quotient by this subgroup is then Ngô's
  $E^\times/B^\times$.
- `normalizationUnits P` is the image in the unit group of $E$ of the unit
  group of `normalization P`, the integral closure $B^\flat$ of $K[[t]]$ in
  $E$. The quotient by this subgroup is Ngô's $E^\times/(B^\flat)^\times$ of
  §3.6.2.
- `transportLattice P φ g` is the image $\varphi(g\,K[[t]]^n)$ of the lattice
  `latticeOf g` of `Langlands.Ngo.LinearSpringer.Points` under a
  $K((t))$-linear isomorphism $\varphi:K((t))^n\to E$.
- `mulSubmodule P e L` is the submodule $e\,L$ of $E$.
- `Intertwines P γ φ` says that $\varphi(\gamma v)=x\,\varphi(v)$ for all $v$,
  where $x$ is the root of $E$. It describes $K((t))^n$ with the action of the
  matrix $\gamma$ as the $K((t))[x]$-module $E$.

## Scope

These are point-level definitions over a field. The comparison of $E$ with
$B\otimes_{K[[t]]}K((t))$ and the structure of $B$ are stated in
`Langlands.Ngo.LinearSpringer.SpectralOrder`.
