# Modified root data and dual groups of the worked covering instances

The module `Langlands.Covering.Dual.CoverDualInstances` states when the modified root datum of a
degree-\(n\) cover is the original root datum or its dual. It identifies the dual groups of the
covers of type \(C\) (the symplectic groups and \(\mathrm{SL}_2\)) and of the
Kazhdan–Patterson covers of \(\mathrm{GL}_r\). It also defines the Kazhdan–Patterson
quadratic form and its matrix, and proves five elementary identities about them. The other nine
declarations are `Prop`-valued statements; this file states them and does not prove them.

## Setting

The conventions are those of the modules `Langlands.Covering.Dual.ModifiedRootDatum` and
`Langlands.Covering.Dual.ModifiedDualGroup` (namespace `Langlands.Covering.Dual`).
`P : RootDatum ι X Y` is a reduced root datum (`[P.IsReduced]`) with `[Finite ι]` and
`[Module.Finite ℤ Y]`, with characters `X` and cocharacters `Y`. `Q : QuadraticForm ℤ Y` is
invariant under every coreflection (`hQ`), and `n : ℕ` is positive (`hn`). Write
\(B_Q\) = `Q.polarBilin`, so \(B_Q(y,z)=Q(y+z)-Q(y)-Q(z)\), and \(Y_{Q,n}\) =
`congruenceLattice Q.polarBilin n` for the lattice of the \(y\) with \(n\mid B_Q(y,z)\) for all
\(z\). With \(n_i=n/\gcd(n,Q(\alpha_i^\vee))\) (`corootScale`),
`modifiedRootDatum P Q n hn hQ` has cocharacters \(Y_{Q,n}\), characters the integral dual of
\(Y_{Q,n}\), coroots \(n_i\alpha_i^\vee\) and roots \(\alpha_i/n_i\).
`modifiedDualPinning P Q n hn hQ b k` is the pinned split group over the field `k`, for the base
`b` of `P`, whose root datum is the dual of the modified datum: the dual group of the cover.

For \(n=1\) every \(n_i\) is \(1\), the lattice \(Y_{Q,1}\) is all of \(Y\), and the modified
datum has the coroots \(\alpha_i^\vee\) and the roots \(\alpha_i\) of `P`. So
`modifiedDualPinning P Q 1 Nat.one_pos hQ b k` is the pinned group of the dual datum of `P`,
the dual group of the linear group. The statements call it the dual group of the cover of degree
one. (`ModifiedRootDatumScaleStatement` with \(n=1\), whose hypotheses then hold, identifies
the modified datum of degree one with `P`.)

In a `RootPairing.Equiv` from `P₁` to `P₂` the weight map goes from the characters of `P₁` to
those of `P₂` and the coweight map, contravariant, from the cocharacters of `P₂` to those of
`P₁`; it sends the coroot of `P₂` at `indexEquiv i` to the coroot of `P₁` at `i`. All types,
including the field `k`, lie in one universe `u`, as in `ModifiedDualGroup`.

## Two general criteria

Neither criterion is in the sources: both are direct computations from the definitions, given
under *Origin*, and the instances below are cases of them.

- `ModifiedRootDatumScaleStatement`. Suppose every element of \(Y_{Q,n}\) is \(n\) times an
  element of \(Y\), and \(\gcd(n,Q(\alpha_i^\vee))=1\) for every root index \(i\). Then there
  is an equivalence `f` from `P` to the modified datum with `f.indexEquiv i = i` for every
  \(i\), whose inverse coweight equivalence \(Y\to Y_{Q,n}\) is \(y\mapsto ny\).
  Origin: \(nY\subseteq Y_{Q,n}\) always holds, so \(Y_{Q,n}=nY\), and \(y\mapsto ny\) is a
  bijection \(Y\to Y_{Q,n}\) because \(Y\) is torsion free. Every \(n_i\) equals \(n\), so
  \(y\mapsto ny\) carries \(\alpha_i^\vee\) to the modified coroot \(n\alpha_i^\vee\), and the
  modified root \(\alpha_i/n\) takes the value \(\langle\alpha_i,y\rangle\) at \(ny\).
- `ModifiedRootDatumPolarStatement`. Suppose that for every \(x\in X\) there is exactly one
  \(y\in Y\) with \(B_Q(y,z)=n\langle x,z\rangle\) for all \(z\in Y\), and that every
  \(Q(\alpha_i^\vee)\) is positive and divides \(n\). Then there is an equivalence `f` from the
  modified datum to the dual datum `P.flip` with `f.indexEquiv i = i` for every \(i\), whose
  coweight equivalence \(X\to Y_{Q,n}\) sends \(x\) to that \(y\).
  Origin: the map \(x\mapsto y\) is linear by uniqueness and lands in \(Y_{Q,n}\). It is
  injective, and it is onto \(Y_{Q,n}\), because the pairing of `P` identifies \(X\) with the
  dual of \(Y\): for \(y\in Y_{Q,n}\) the functional \(B_Q(y,\cdot)/n\) is integral. Weyl
  invariance gives \(B_Q(\alpha_i^\vee,z)=Q(\alpha_i^\vee)\langle\alpha_i,z\rangle\)
  (`polarBilin_coroot`). Since \(Q(\alpha_i^\vee)\) is positive and divides \(n\),
  \(n_i=n/Q(\alpha_i^\vee)\), so the root \(\alpha_i\) goes to the modified coroot
  \(n_i\alpha_i^\vee\). Positivity matters: for a negative \(Q(\alpha_i^\vee)\) the image of
  \(\alpha_i\) is \(-n_i\alpha_i^\vee\).

## Two transfers to dual groups

These two statements pass from an equivalence of root data to a pinned isomorphism of dual
groups. Their hypothesis is the conclusion of one of the criteria, so each criterion followed by
the matching transfer gives the dual group of the cover. Like the criteria, they are not stated
in the sources; their derivation is given under *Origin*.

- `ModifiedDualGroupOfEquivStatement`. Suppose there is an equivalence from `P` to the modified
  datum of degree \(n\) that is the identity on indices. Then for every base `b` and field `k`,
  `modifiedDualPinning P Q n hn hQ b k` is isomorphic, as a pinned group (`SplitPinning.Iso`),
  to `modifiedDualPinning P Q 1 Nat.one_pos hQ b k`.
- `ModifiedDualGroupOfFlipEquivStatement`. Suppose there is an equivalence from the modified
  datum of degree \(n\) to `P.flip` that is the identity on indices. Let `b` be a base and `k` a
  field, and let `H` be an affine group scheme over `Spec k` with a pinning `p`. Let `g` be an
  equivalence from `P` to `p.rootDatum` with \(i\in\) `b.support` exactly when
  `g.indexEquiv i` is a simple index of `p`. Then `modifiedDualPinning P Q n hn hQ b k` is
  isomorphic to `p` as a pinned group. The dual group of the cover then has root datum `P`
  itself.

Origin: both follow from two results of the Library. The theorem `pinnedIsomorphism` (statement
`PinnedIsomorphismStatement`) lifts an equivalence of the root data of two pinnings that matches
their simple indices to a pinned isomorphism. The equivalence `modifiedDualPinningEquiv`
identifies the root datum of `modifiedDualPinning` with the dual of the modified datum. Its index
map is the identity (`modifiedDualPinningEquiv_indexEquiv`), and the pinning's simple indices
are those of `b` (`modifiedDualPinning_base_support`). For the first transfer, the modified
datum of degree one is also equivalent to `P` by the identity on indices
(`ModifiedRootDatumScaleStatement` with \(n=1\)), so the root data of both pinnings are
equivalent to the dual of `P` with matching simple indices.

## Type C: the symplectic groups and SL₂

`SymplecticCoverDualStatement` and `SymplecticCoverDualGroupStatement` assume:

- a base `b` of `P` whose support is numbered by `e : b.support ≃ Fin (r + 1)`, with
  `P.pairing i j = CartanMatrix.C (r + 1) (e i) (e j)` for simple `i` and `j`;
- coroots spanning `Y` (`P.corootSpan ℤ = ⊤`), that is, `P` is simply connected;
- \(Q=1\) at the coroot of the simple root numbered `Fin.last r`.

In Mathlib's matrix `CartanMatrix.C`, with `P.pairing i j` equal to
\(\langle\alpha_i,\alpha_j^\vee\rangle\), the last simple root is the long one. In the usual
coordinates the simple roots are \(e_1-e_2,\dots,e_r-e_{r+1}\) and \(2e_{r+1}\). The module
`SymplecticMatrix.TypeCPinning` uses the same numbering. So `P` is the root datum of
\(\mathrm{Sp}_{2r+2}\): \(Y=\mathbb Z^{r+1}\), the coroots are \(\pm e_i\pm e_j\) and
\(\pm e_i\), and \(Q(y)=\sum y_i^2\). Indeed sign changes and permutations of the coordinates
lie in the Weyl group, so a Weyl-invariant form is \(a\sum y_i^2\), and \(Q(e_{r+1})=1\) gives
\(a=1\).

- `SymplecticCoverDualStatement`: for odd \(n\) there is an equivalence from `P` to the
  modified datum. For even \(n\) there is one from the modified datum to `P.flip`. In both cases
  `indexEquiv` is the identity.
- `SymplecticCoverDualGroupStatement`: over every field `k`, the dual group of the cover is
  isomorphic, as a pinned group:
  - for odd \(n\), to the dual group of the cover of degree one, which is the split group of type
    \(B_{r+1}\), \(\mathrm{SO}_{2r+3}\);
  - for even \(n\), to the split symplectic group
    `SymplecticMatrix.groupScheme (Fin (r + 1)) (CommRingCat.of k)` with one of its pinnings.
- `SpecialLinearTwoCoverDualGroupStatement` is the rank-one case. It assumes
  `e : b.support ≃ Fin 1` (so the Cartan matrix is \((2)\)), spanning coroots and
  \(Q=1\) at the simple coroot. For odd \(n\) the dual group of the cover is isomorphic, as a
  pinned group, to the dual group of degree one, of type \(\mathrm{PGL}_2\). For even \(n\) it is
  isomorphic to the group `SpecialLinear.groupScheme (Fin 2) (CommRingCat.of k)` with one of its
  pinnings (\(\mathrm{SL}_2=\mathrm{Sp}_2\)).

Origin. In the coordinates above \(B_Q(y,z)=2\sum y_iz_i\). Every coroot \(\pm e_i\pm e_j\),
among them the coroots \(e_i-e_{i+1}\) of the short simple roots, has \(Q=2\). Every coroot
\(\pm e_i\), among them the coroot \(e_{r+1}\) of the long simple root \(2e_{r+1}\), has
\(Q=1\). For odd \(n\), \(n\mid 2y_i\) forces \(n\mid y_i\), so \(Y_{Q,n}=nY\), and every
\(\gcd(n,Q(\alpha^\vee))\) is \(1\): the scale criterion applies. For even \(n\),
\(y=nx/2\) is the unique solution of \(B_Q(y,z)=n\langle x,z\rangle\), and both values of
\(Q\) are positive and divide \(n\): the polar criterion applies. The group statements then
follow by the two transfers. The dual group for even \(n\) has root datum `P`, that of
\(\mathrm{Sp}_{2r+2}\). The theorem `TypeCPinning.exists_splitPinning` gives a pinning of the
split symplectic group with spanning coroots and Cartan matrix `CartanMatrix.C (r + 1)`. The
theorem `specialLinearSimplyConnectedPinning` gives one of \(\mathrm{SL}_2\) with spanning
coroots. A simply connected root datum is determined by its Cartan matrix: the Library's theorem
`corootSpanCartanEquiv` gives an equivalence of `P` with the root datum of that pinning matching
the simple roots, the equivalence `g` of the second transfer.

## The Kazhdan–Patterson form

For \(r\in\mathbb N\) and \(c\in\mathbb Z\):

- `kazhdanPattersonMatrix r c` is the upper triangular \(r\times r\) integer matrix
  \((t_{ij})\) with \(c\) on the diagonal and \(2c+1\) above it.
- `kazhdanPattersonForm r c : QuadraticForm ℤ (Fin r → ℤ)` is the quadratic form of that matrix,
  \(Q_c(y)=\sum_{i\le j}t_{ij}y_iy_j=c\,(\sum_i y_i)^2+\sum_{i<j}y_iy_j\).
- `kazhdanPattersonMatrix_add_transpose` (proved): \(t_{ij}+t_{ji}=2c+1-\delta_{ij}\).
- `polarBilin_kazhdanPattersonForm` (proved):
  \(B_{Q_c}(y,z)=(2c+1)(\sum y_i)(\sum z_j)-\sum y_iz_i\), so \(B(e_i,e_i)=2c\) and
  \(B(e_i,e_j)=2c+1\) for \(i\ne j\). The proof expands both bilinear forms of the matrix and
  uses `kazhdanPattersonMatrix_add_transpose` termwise.
- `two_mul_kazhdanPattersonForm` (proved): \(2Q_c(y)=(2c+1)(\sum y_i)^2-\sum y_i^2\), the
  diagonal case of the polarization.
- `kazhdanPattersonForm_single_sub_single` (proved): \(Q_c(e_a-e_b)=-1\) for \(a\ne b\), from
  the previous identity.
- `kazhdanPattersonForm_comp_perm` (proved): \(Q_c(y\circ\sigma)=Q_c(y)\) for every permutation
  \(\sigma\) of the coordinates, since both sums in the previous identity are permutation
  invariant. The Weyl group of \(\mathrm{GL}_r\) acts on \(\mathbb Z^r\) by these permutations,
  so \(Q_c\) is Weyl invariant for \(\mathrm{GL}_r\).

The two statements:

- `KazhdanPattersonCongruenceStatement`: for \(n>0\), \(y\in Y_{Q_c,n}\) exactly when
  \(n\mid y_i-y_j\) for all \(i,j\) and \(c_{n,r}=n/\gcd(2cr+r-1,n)\) divides every \(y_i\).
  Origin: \(B(y,e_j)=(2c+1)\sum_iy_i-y_j\). These are all divisible by \(n\) exactly when the
  coordinates are congruent modulo \(n\), say to \(t\), and \(n\mid((2c+1)r-1)\,t\), that is,
  \(c_{n,r}\mid t\). When \(2cr+r-1=0\) the gcd is \(n\) and \(c_{n,r}=1\).
- `KazhdanPattersonCoverDualStatement`. Let `cY : Y ≃ₗ[ℤ] (Fin r → ℤ)` carry every coroot of
  `P` to some \(e_a-e_b\) with \(a\ne b\), and let \(Q\) be \(Q_c\circ\)`cY`, that is,
  `(kazhdanPattersonForm r c).comp cY`. Assume \(Q\) is invariant under every coreflection
  (`hQ`) and \(\gcd(2cr+r-1,n)=1\). Then there is an equivalence from `P` to the modified datum
  with `indexEquiv` the identity. Moreover, for every base and field, the dual group of the cover
  is isomorphic, as a pinned group, to the dual group of the cover of degree one.
  Origin: \(Q=-1\) at every coroot, and by the congruence description \(Y_{Q,n}=nY\); the
  scale criterion applies, followed by the first transfer.
  The invariance `hQ` is a hypothesis because `modifiedRootDatum` needs it. It holds for
  \(\mathrm{GL}_r\) in its standard coordinates, where the coreflection at \(e_a-e_b\) exchanges
  the coordinates \(a\) and \(b\), by `kazhdanPattersonForm_comp_perm`. It is not a
  consequence of the condition on the coroots alone, which does not determine the roots: in
  \(\mathbb Z^2\), the root \(2e_1^*\) with coroot \(e_1-e_2\) gives a root datum whose
  coreflection does not preserve \(Q_0(y)=y_1y_2\).

## Comparison with the sources

- Gan–Gao §16.1.2 treat \(\mathrm{Sp}_{2r}\) with \(n=2\). They number the simple coroots so
  that \(\alpha_1^\vee\) is the short one, with \(Q(\alpha_1^\vee)=1\) and
  \(Q(\alpha_i^\vee)=2\) for \(i\ge2\), and find \(Y_{Q,2}=Y\). Weissman §4.3 numbers
  \(\mathrm{Mp}_{2n}\) the same way, finds \(Y_Q=Y\) and the dual group \(\mathrm{Sp}_{2n}\),
  and his Table 1 (p. 133) lists \(\mathrm{Sp}_{2n}\) as the dual group of
  \(\mathrm{Mp}(2n)\). The Library uses Mathlib's numbering, in which the long simple root is the
  last one. The statements here cover every degree \(n\). For \(n\ne2\) they rest on the
  computation in the *Origin* paragraph above, not on a statement in these sources.
- Gan–Gao §16.2 define the Kazhdan–Patterson covers of \(\mathrm{GL}_r\) by
  \(B(e_i,e_i)=2c\) and \(B(e_i,e_j)=2c+1\) for \(i\ne j\). They note
  \(Q(\alpha_i^\vee)=-1\), give \(Y_{Q,n}\) as above, and state that the dual group is
  \(\mathrm{GL}_r\) when \(\gcd(2cr+r-1,n)=1\). The quadratic form \(Q_c\) here has exactly
  that polarization. Gan–Gao describe the dual group for general \(n\) as a subgroup of
  \(\mathrm{GL}_r\times\mathrm{GL}_1\); this module does not state that description.
- The modified root datum is Weissman's Construction 1.3, and the dual group that of Gan–Gao
  §5.1, as recorded in `ModifiedRootDatum` and `ModifiedDualGroup`.

## Sources

- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), §16.1.2, printed p. 265, and §16.2, printed pp. 267–268
  (one-based PDF pp. 283 and 285–286 of the volume). Registered as
  `gan-gao-2018-langlands-weissman-program` with SHA-256
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
- Martin H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math. 696
  (2014), §4.3, printed p. 126, and Table 1 on printed p. 133 (one-based PDF pp. 38
  and 45). Registered as `weissman-2014-split-metaplectic-groups` with SHA-256
  `52b8015c678377f6f0d2e9d9995558ba8a77a8fc870bce5c252c0decb1db78b3`.
  [Published article](https://doi.org/10.1515/crelle-2012-0111)
