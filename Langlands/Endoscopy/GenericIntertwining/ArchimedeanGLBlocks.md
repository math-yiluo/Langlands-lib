# Archimedean general linear blocks and the split central action at minus one

`ArchimedeanGLBlocksStatement` is the archimedean counterpart of
`ClassicalGLBlocksStatement`. It gives a criterion for the signed block
tests of `ClassicalCentralBlocksStatement` at $t=-1$ when the inducing
representation is built from representations of $\mathrm{GL}_s(\mathbb R)$
and $\mathrm{GL}_s(\mathbb C)$.

## Source

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Appendix A.6, proof of Lemma A.6.1,
pp. 153–155. There the central element $z(w_2,w_1)=(-1)^{\lambda^\vee}$
lies in the split centre of the Levi. Its action is computed from the
description of central characters in the local Langlands correspondence
for general linear groups:
$$
 \omega_{\pi_\lambda}\bigl((-1)^{\lambda^\vee}\bigr)=\lambda^\vee(m(u)),
$$
where $u\in W_F$ maps to $-1$ under $W_F^{\mathrm{ab}}\cong F^\times$ and
$\phi_\lambda(u)=m(u)\rtimes u$. For $F=\mathbb R$ one can take
$u=j$. For $F=\mathbb C$ the Weil group is $\mathbb C^\times$ and $u=-1$.
On a general linear block the scalar is the determinant of the standard
Weil parameter at $u$.

Knapp, *Local Langlands correspondence: the archimedean case*, Proc.
Sympos. Pure Math. 55, Part 2 (1994), p. 399, describes admissibility,
$K$-finite vectors and infinitesimal equivalence. For $\mathrm{GL}_s(\mathbb R)$,
`IsRealLanglandsParameter` uses the one- and two-dimensional Weil
representations and their associated blocks in (3.1)–(3.5) and Theorem 2,
pp. 401–403. For $\mathrm{GL}_s(\mathbb C)$, `IsComplexLanglandsParameter`
uses the quotient induced from $s$ characters of $\mathbb C^\times$ in
§4, (4.1)–(4.5) and Theorems 4–5, pp. 405–406.

For real blocks of sizes $n_j$ twisted by $|\det|^{t_j}$, the Library
orders the blocks by decreasing $\operatorname{Re} t_j$. Knapp's (2.5),
p. 400, prints $\operatorname{Re} t_j/n_j$. The per-coordinate exponent
for the upper triangular parabolic is $t_j$, as explained in
`Langlands/Representation/Archimedean/RealGenericParameterReduction.md`.
For tempered parameters all real parts vanish, so both orders allow
every permutation. The determinant of a direct sum is independent of
the order in either case.

## The generators

Fix a group $M$, a complex representation $\pi$ of $M$ on $V$, an element
$m\in M$, a homomorphism $\tau:\mathbb Z^n\to\mathbb C^\times$ and a vector
$y\in\mathbb Z^n$. A vector $z\in V$ lies in
`ArchimedeanGLBlocks.realGenerators π m τ y` when the following data exist.

* A rank $s$ and a subgroup $H'\le\mathrm{GL}_s(\mathbb R)$ containing
  $-I_s$, with homomorphisms $\iota:H'\to M$ and $\chi:H'\to\mathbb C^\times$
  such that $\iota(-I_s)=m$ and $\chi(-I_s)=1$. The character $\chi$
  allows split twists, such as a power of $|\det|$.
* A Hilbert representation $\sigma$ of $\mathrm{GL}_s(\mathbb R)$ (a
  `HilbertRepresentation`), and a `Block ℝ s` whose $(\mathfrak g,K)$-module
  of $K$-finite functions is irreducible (`IsIrreducibleGKModule`).
* A list of real blocks `ds` that is a Langlands parameter of the block
  (`IsRealLanglandsParameter`). In particular the standard module of `ds`
  maps nonzero to the $(\mathfrak g,K)$-module of the block.
* $\sigma$ is infinitesimally equivalent to the block's representation
  (`IsInfinitesimallyEquivalent`, with $K=\mathrm O(s)$). Either $\sigma$ is
  topologically irreducible (`HilbertRepresentation.IsIrreducible`), or
  its smooth $K$-finite vectors (`kFiniteSmoothVectors`) are dense.
* $\tau(y)$ or $\tau(-y)$ equals the determinant of `realModel ds`, the
  standard Weil parameter of `ds`, at `RealWeil.j`. Either orientation of
  a signed block is permitted.
* A linear map $f:\sigma.\mathrm{Space}\to V$ with
  $\pi(\iota h)(f w)=\chi(h)\,f(\sigma(h)w)$ for all $h\in H'$, and a vector
  $x$ with $f x=z$.

`ArchimedeanGLBlocks.complexGenerators` is defined in the same way for
$\mathrm{GL}_s(\mathbb C)$ with $K=\mathrm U(s)$. It uses a list of complex
characters `ds` that is a Langlands parameter (`IsComplexLanglandsParameter`)
and the determinant of `complexModel ds` at $-1\in$ `ComplexWeil`. This case
covers complex groups and the $\mathrm{GL}(\mathbb C)$ factors of Levi
subgroups of real unitary groups. `ArchimedeanGLBlocks.generators` is the
union of the two sets. The rank, subgroup, maps, representation, block and
parameter may differ from generator to generator.

Temperedness is not part of the hypotheses. The tempered blocks are a
special case, since the generators only require a Langlands parameter.

## The statement

Let a frame $U$ realize the Levi $L$ of kind $k$ in a topological group
$G$, with parabolic $D$, matrices over a field $K$ and split central
cocharacters evaluated over a field $B$ with $K$ a $B$-algebra. Fix $\tau$, a subgroup $H\le G$ and a
complex representation $\sigma$ of $H$ on $V$. Taking for $H$ the Levi
`D.M` gives a representation of the Levi itself. Taking `zeroLeviSubgroup`
gives a representation of the zero Levi $^0M$.

For each coordinate $i$ with $f_i\ne0$ on the split centre, let $b_i$ be
the signed block `block L i` of `ClassicalCentralBlocksStatement`.
Suppose there is $m\in H$ whose matrix in the frame is the diagonal matrix
`torus` of $b_i$ at $-1$, and such that
`ArchimedeanGLBlocks.generators σ m τ (block L i)` spans $V$. Then for every
split central cocharacter $y$ the element $\operatorname{eval}(y,-1)$ of
the Levi lies in $H$, and
$$
 \sigma(\operatorname{eval}(y,-1))\,x=\tau(y)\,x\qquad(x\in V).
$$

The block realizations, the spanning property and the identification of
$\tau$ on each block with the determinant of a standard Weil parameter are
hypotheses. A typical source of the spanning property is a tensor product
of representations of the general linear factors and of the smaller
classical group: pure tensors span, and fixing all factors but one gives
a linear map that intertwines that factor, twisted by a split character,
with the restriction of the Levi representation. The statement does not
assume that $-I_s$ acts by a scalar on any $\mathrm{GL}_s$ representation.
That scalar action is what a proof has to derive from the Langlands
parameter.
