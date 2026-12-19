# Proof of the central splitting of the diagram

The theorem `diagramCenters` in this module proves
[`DiagramCentersStatement`](DiagramCenters.md) at the universe level `u` of
the field \(k\). See the statement page for the notation \(D, D', E, A, B,
\bar H = H, \bar G = G\), the maps \(\pi, f, e_1, e_2, g, e, h\) and the
two coordinate maps. The module also proves
`centralCoordinates_bijective`: for a based root datum \(C\) and an
injective map \(a : M \to Y_C\) whose image is the integral coroot lattice,
the map \((x, z) \mapsto a(x) + z\) from
\(k \otimes M \oplus k \otimes Z_C\) to \(k \otimes Y_C\) is bijective for
every field \(k\) of characteristic zero. Here \(Z_C\) is
`CentralProjection.centralLattice C`, the common kernel of the roots, and all
tensor products are over \(\mathbb Z\).

The proof proves directly what it needs about the torus quotient and the
coroot images; it does not use `DiagramTorusStatement` or
`DiagramRootScaleStatement`. The hypothesis `DiagramSemisimple A` is not
used. The Library results used besides the statement module are
`Langlands.Ngo.finite_weylGroup` (the Weyl group of a root pairing with
finitely many roots is finite) and Mathlib.

## Base change along a field of characteristic zero

A field of characteristic zero is torsion free, hence flat over
\(\mathbb Z\) (`int_flat`), so scalar extension to \(k\) keeps injective
maps of abelian groups injective (`baseChange_injective`). In particular
\(k \otimes Z_C \to k \otimes Y_C\) is injective. A \(k\)-subspace of
\(k \otimes M\) containing every \(1 \otimes m\) is everything
(`mem_of_one_tmul`), and two \(k\)-linear maps out of \(k \otimes M\) agree
once they agree on every \(1 \otimes m\) (`tensor_ext`).

## The Weyl norm on cocharacters

Let \(W\) be the Weyl group of the flipped datum of \(C\), which acts on the
cocharacters \(Y_C\); it is finite by `Langlands.Ngo.finite_weylGroup`. Put
\(n = |W|\) and \(N = \sum_{w \in W} w\). The lemmas `weyl_sub_mem`,
`weyl_fixed_iff` and `norm_kills_span` repeat private lemmas of the same
names in `Langlands.Endoscopy.Weighted.CentralProjection.IsogenyDenominatorProof`,
which cannot be imported. By the reflection formula and induction on
\(W\), each \(wy - y\) lies in the integral coroot span \(R\)
(`weyl_sub_mem`), and the \(W\)-invariants are the common kernel of the
roots (`weyl_fixed_iff`). Hence \(N\) takes values in \(Z_C\)
(`norm_mem_central`), \(n y - N y \in R\) (`sub_norm_mem_coroot`), and
\(N z = n z\) for \(z \in Z_C\) (`norm_central`). Finally \(N\) vanishes on
\(R\) (`norm_kills_span`): \(N r\) lies in \(R\) and in the kernel of the
root form, and these are disjoint
(`RootPairing.disjoint_rootSpan_ker_rootForm`).

`centralCoordinates_bijective` follows. After base change, \(N_k\) kills
the image of \(a_k\) and is multiplication by \(n \ne 0\) on
\(k \otimes Z_C\). If \(a_k(x) + z = 0\), applying \(N_k\) gives
\(n z = 0\), so \(z = 0\), and then \(x = 0\) by injectivity of \(a_k\). For
surjectivity it suffices to reach \(1 \otimes y\): writing
\(n y - N y = a(m)\), the pair \((n^{-1} \otimes m,\, 1 \otimes N y)\) maps
to \(1 \otimes y\).

## The twist and the quotient map

Write \(\theta\) for `diagramTwist T.θ`, \(n\) for `T.n` and
\(N = \sum_{0 \le i < n} \theta^i\) for `diagramNorm T.θ T.n`. From
`DiagramTorusQuotient`: \(\pi \theta = \pi\), since \(x - \theta x\) lies in
the kernel (`pi_twist`), so \(\pi N_d x = d\, \pi x\) for every orbit
length \(d\) (`pi_diagramNorm`). Since \(\theta^n = 1\), the norm is
\(\theta\)-fixed and unchanged by precomposition with \(\theta\)
(`twist_diagramNorm`, `diagramNorm_twist`). If \(\pi x = 0\), then
\(m x = y - \theta y\) with \(m > 0\), so \(m N x = 0\) and \(N x = 0\)
(`diagramNorm_eq_zero`). Since \(Y_{D'}\) is a projective
\(\mathbb Z\)-module and \(\pi\) is onto, \(\pi\) has a section \(\sigma\),
and \(N\) factors as \(N' \circ \pi\) with \(N' = N\sigma\)
(`exists_normFactor`).

After base change, \(N_k\) is multiplication by \(n\) on
\(\theta_k\)-fixed vectors (`normMap_baseChange_fixed`). Hence a
\(\theta_k\)-fixed vector \(v\) with \(\pi_k v = 0\) is zero, since
\(n v = N'_k \pi_k v = 0\) (`pi_injOn_fixed`).

## The coordinate maps and the fixed-to-quotient map

The first coordinate map is bijective by `centralCoordinates_bijective` for
\(D'\) and \(e_1\), whose image is the coroot lattice by `firstCover`.

`second_bijective`: the map \(e\) is injective because \(g e = f\) is.
Apply `centralCoordinates_bijective` to \(G\) with \(e\) (`cover`) and to
\(H\) with \(h^{-1} e_2\) (`secondCover`). The second coordinate map is the
composite
\[
 (x, (u, v)) \longmapsto \bigl(h_k(h^{-1}e_2\,x + u),\, v\bigr)
 \longmapsto e\,h_k(h^{-1}e_2\,x + u) + v,
\]
a composite of bijections since \(h_k\) is invertible.

`pig_bijective`: the composite \(\pi_k g_k\) is bijective. The values of
\(g_k\) are \(\theta_k\)-fixed (`gk_fixed`, from the field `fixed` of
`DiagramAmbient`), so injectivity follows from `pi_injOn_fixed` and
injectivity of \(g_k\). For surjectivity write \(y = \pi x\). The norm
\(N x\) is fixed, so \(N x = g u\), and
\(\pi_k g_k(n^{-1} \otimes u) = n^{-1} \otimes \pi N x = 1 \otimes y\).

## Roots and coroots

`pi_g_mem_central`: if \(w \in Y_G\) is killed by every root
\(\bar\beta_i\) indexed by `barredIndex`, then \(\pi g w \in Z_{D'}\).
Indeed `firstIndex` enumerates the roots of \(D'\), and on the fixed vector
\(g w\) the orbit sum `diagramRootSum` is \(d_i\) times the value of the
ambient root \(\alpha_i\). So `first` and `barred` give
\[
 \alpha'_i(\pi g w) = c_i\, d_i\, \alpha_i(g w) \cdot s_i
 = c_i\, d_i\, \bar\beta_i(w) = 0,
\]
where \(s_i\) is the second root factor and \(c_i\) the norm factor.

`coroot_image`: the fields `secondCoroot` and `firstCoroot` of the root
table and `pi_diagramNorm` give
\[
 \pi f e_2\bigl(\check\beta_{\sigma(i)}\bigr) = m_i\, e_1(\check\alpha_i),
\]
with \(\sigma\) = `matchRoot` and \(m_i\) = `P.multiplier i`, which is
positive (`multiplier_pos`).

`mem_span_coroots`: since `DiagramSemisimple B` says that the coroots span
\(\mathbb Q \otimes Y_B\), the vectors \(1 \otimes \check\beta_j\) span
\(k \otimes Y_B\), by the \(\mathbb Q\)-linear map
\(\mathbb Q \otimes Y_B \to k \otimes Y_B\).

## The splitting

Let \(F\) and \(S\) be the two coordinate maps and set
\[
 L = F^{-1} \circ \pi_k g_k \circ S :
 (k \otimes Y_B) \oplus (Z_H(k) \oplus Z_G(k)) \;\simeq\;
 (k \otimes Y_A) \oplus Z_{D'}(k),
\]
a linear equivalence by the two bijectivity results above. It preserves
the two summands.

* The semisimple summand goes to the semisimple summand. By
  `mem_span_coroots` it suffices to check the vectors
  \(1 \otimes \check\beta_{\sigma(i)}\), and `coroot_image` gives
  \(\pi g S(1 \otimes \check\beta_{\sigma(i)}, 0) = F(m_i \otimes
  \check\alpha_i, 0)\), using `lift` (\(g e = f\)).
* The central summands go to the central summand. It suffices to check
  integral central cocharacters. For \(u \in Z_H\) the field `second` shows
  that \(e h u\) is killed by every \(\bar\beta_i\), and every
  \(v \in Z_G\) is killed by all roots of \(G\). In both cases
  `pi_g_mem_central` places \(\pi g\) of the vector in \(Z_{D'}\).

A linear equivalence of direct sums that preserves both summands is the
product of two linear equivalences (`block_diag`), so
\(L(x, y) = (a x, b y)\). Put \(s = a^{-1}\) and \(z = b^{-1}\). Then
\(\pi_k g_k S(s x, z y) = F(x, y)\), which is `IsDiagramSplitting`. The
coroot computation above gives \(L(m_i^{-1} \otimes \check\beta_{\sigma(i)},
0) = (1 \otimes \check\alpha_i, 0)\), which is the coroot formula for \(s\).
Uniqueness holds because \(\pi_k g_k \circ S\) is injective, so any pair
\((s', z')\) with the splitting property agrees with \((s, z)\).

For an inverse \(j\) in the sense of `IsDiagramInverse`, the difference
\(j(F(x, y)) - g_k S(s x, z y)\) is \(\theta_k\)-fixed (both terms are) and
killed by \(\pi_k\) (both terms map to \(F(x, y)\)), so it vanishes by
`pi_injOn_fixed`.
