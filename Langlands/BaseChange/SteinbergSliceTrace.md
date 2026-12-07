# Steinberg traces on determinant slices of parahoric orders

## Statement

Let \(p\) be a prime, \(F\) a \(p\)-adic field (the binder `PadicField p`
with its topological data) with valuation ring \(\mathfrak o\),
uniformizer \(\varpi\) and absolute value \(|\cdot|\), and let
\(G = \mathrm{GL}_{m+1}(F)\). For a block shape \(\alpha\) of \(m + 1\)
write \(I_\alpha\) for the standard parahoric subgroup
`rotationParahoric hπ α`. Its order \(\operatorname{Lie} I_\alpha\) is the
predicate `InOrd (blkOf α)`. Write \(I\) for the Iwahori subgroup, the case
of the singleton shape \((1, \dots, 1)\). For an integer \(a\) let

\[
S_{\alpha,a} = \{x \in G : x \in \operatorname{Lie} I_\alpha,\
|\det x| = |\varpi|^a\}.
\]

`SteinbergSliceTraceStatement` says that there is a representation
\(\mathrm{St}\) of \(G\) with the following properties:

- it is irreducible and square-integrable;
- its character takes the value \((-1)^m\) at every regular elliptic
  element;
- for every uniformizer \(\varpi\), Haar measure \(\mu\), block shape
  \(\alpha\), integer \(a\) and Schwartz–Bruhat function \(f\) equal to the
  characteristic function of \(S_{\alpha,a}\), its character at \(f\) (the
  distribution `Character.distribution`) is
  \(\operatorname{mes}(I_\alpha)\) if \(\alpha\) is the singleton shape
  and \(a \ge 0\), and \(0\) otherwise.

The theorem `steinbergSliceTrace` proves this. Like the slice theorems it
combines, the statement takes as a hypothesis a Schwartz–Bruhat function
with the values of the characteristic function of \(S_{\alpha,a}\).

## Source

This is Waldspurger's lemma V 10 (*Sur les intégrales orbitales tordues
pour les groupes linéaires : un lemme fondamental*, Canad. J. Math. 43
(1991), printed pp. 874–877), which says
\(\operatorname{trace} \mathrm{St}(f^X_\alpha) = 0\) for
\(\alpha \ne (1, \dots, 1)\) and \((1 - X)^{-1}\) for
\(\alpha = (1, \dots, 1)\). There \(f_\alpha\) (IV 2, printed p. 862) is the
characteristic function of \(G \cap \operatorname{Lie} I_\alpha\) divided
by \(\operatorname{mes}(I_\alpha)\), and
\(f^X_\alpha(g) = X^{\operatorname{val} \det g} f_\alpha(g)\). The remark
after the lemma says that the identity is read coefficientwise in \(X\). The
coefficient of \(X^a\) in \(f^X_\alpha\) is
\(\operatorname{mes}(I_\alpha)^{-1}\) times the characteristic function of
\(S_{\alpha,a}\). The coefficient of \(X^a\) in \((1 - X)^{-1}\) is \(1\)
for \(a \ge 0\) and \(0\) for \(a < 0\). By linearity, this is the
conclusion here.

The source assumes throughout that \(F\) is a nonarchimedean local field of
characteristic zero (Introduction, printed p. 852; I 1, printed p. 853). A
`PadicField p` is a finite extension of \(\mathbb Q_p\); as \(p\) ranges over
the primes these are exactly the nonarchimedean local fields of
characteristic zero, so the statement covers the source's setting. The
representation is the one of `SteinbergParahoricRotationTraceStatement`,
which is stated over `PadicField p`.

The source normalizes the Haar measure by \(\operatorname{mes}(K) = 1\)
(I 2, printed p. 853). The character at a fixed test function and
\(\operatorname{mes}(I_\alpha)\) are both linear in \(\mu\), so the statement
for every Haar measure \(\mu\) is equivalent to the source's.

## Proof

Take the representation \(\mathrm{St}\) given by
`steinbergParahoricRotationTrace`. It is irreducible and square-integrable
with character \((-1)^m\) on the regular elliptic set. For every shape
\(\beta\) and integer \(k\), its character at
`normalizedRotationTest hπ β μ k` (the characteristic function of
\(\zeta^k I_\beta\) divided by \(\operatorname{mes}(I_\beta)\)) is
\((-1)^{mk}\) if \(\beta\) is the singleton shape and \(0\) otherwise.

**Fixed spaces.** For \(k = 0\) the test function is the normalized
indicator of \(I_\beta\). The character at the normalized indicator of a
compact open subgroup \(K\) is the dimension of the space of \(K\)-fixed
vectors: the operator of the normalized indicator maps into the
\(K\)-fixed vectors and is the identity there
(`SteinbergSliceTrace.distribution_normalizedIndicator`). Hence the
\(I\)-fixed space of \(\mathrm{St}\) is a line and its \(I_\beta\)-fixed
space is zero for every other shape \(\beta\).

**Rotation scalar.** For the singleton shape and \(k = 1\), the character
at `normalizedRotationTest hπ I μ 1` is \((-1)^m\).

**Slices.** If \(\alpha\) is not the singleton shape, the
\(I_\alpha\)-fixed space is zero and `lieParahoricSliceTraceVanishing`
gives the value \(0\). If \(\alpha\) is the singleton shape, the three
properties above are the hypotheses of `iwahoriSliceTrace`, which gives
\(\operatorname{mes}(I)\) for \(a \ge 0\) and \(0\) for \(a < 0\).
