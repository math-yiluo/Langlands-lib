# Waldspurger's lemma V 7 for exponents prime to \(e\)

Let \(F\) be a nonarchimedean local field with ring of integers
\(\mathfrak o\), residue field \(k\) and uniformizer \(\varpi\). Let
\(m + 1 = es\), and let \(\zeta \in GL_{m+1}(F)\) be Waldspurger's element
(IV 1, printed p. 862), which is `iwahoriRotation`. It has ones on the
superdiagonal and \(\varpi\) in the lower left corner. For a block shape
\(\gamma\) of \(m + 1\), \(I_\gamma\) is `J0 F (blkOf γ)`, the preimage in
\(GL_{m+1}(\mathfrak o)\) of the standard parabolic subgroup
\(P_\gamma(k)\). For a block shape \(\alpha = (\alpha_1, \dots, \alpha_t)\)
of \(s\), \(\alpha^e\) is `repeatShape α e (m + 1) hN`, and
\(\alpha_1 + \dots + \alpha_i\) is `α.startN i`.

## Statement

`cyclicRotationVanishing` proves `CyclicRotationVanishingStatement`. Fix
data as follows:

* \(m + 1 = es\) and a block shape \(\alpha\) of \(s\);
* a natural number \(d\) prime to \(e\);
* a character \(\varepsilon : F^\times \to \mathbb C^\times\) that is
  trivial on the unit group \(\mathfrak o^\times\). In Lean this is the
  condition \(\varepsilon(u) = 1\) whenever `valuation F u = 1`, where
  `valuation F` is the multiplicative valuation of \(F\), whose value
  \(1\) on \(F^\times\) is taken exactly on \(\mathfrak o^\times\);
* an index \(i \le t\) with
  \(\varepsilon(\varpi)^{\alpha_1 + \dots + \alpha_i} \ne 1\);
* a distribution \(D\) on \(GL_{m+1}(F)\), that is, a \(\mathbb C\)-linear
  form on Schwartz–Bruhat functions (`Distribution`), with
  \[
    D\bigl(x \mapsto f(g x g^{-1})\bigr) = \varepsilon(\det g)\, D(f)
  \]
  for all \(g\) and \(f\).

Then \(D(f) = 0\) for the characteristic function \(f\) of
\(\zeta^{sd} I_{\alpha^e}\). In Lean, \(f\) is any Schwartz–Bruhat function
whose values are those of
`SubfieldOrbitalDescent.rotationCosetIndicator hπ (repeatShape α e (m + 1) hN) (s * d)`.

### Relation to the source

Waldspurger, V 7 (printed pp. 872–873), states this for \(e \ge 1\),
\(d \in \mathbb Z\) and an \(\varepsilon\)-variant distribution, in
the setting of II 1 (\(F\) of characteristic zero, \(\varepsilon\) of
finite order \(r\)). The function \(f^{d,e}_\alpha\) there (IV 1,
printed p. 862) is \(\mathrm{mes}(I_{\alpha^e})^{-1}\) times the
characteristic function of \(\zeta^{nd/e} I_{\alpha^e}\), and
\(nd/e = sd\). The Lean statement uses the characteristic function itself.
Since \(\mathrm{mes}(I_{\alpha^e})\) is positive and finite and \(D\) is
\(\mathbb C\)-linear, \(D\) vanishes on one function exactly when it
vanishes on the other. By II 2 (printed p. 857),
\(D\) is \(\varepsilon\)-variant when
\(D[\mathrm{Ad}(g)f] = \varepsilon(\det g)^{-1} D(f)\). With
\(\mathrm{Ad}(g)f = f(g^{-1} \cdot g)\), this is the displayed condition
for \(g^{-1}\). The source assumes that \(\varepsilon\) is unramified of
order \(r\) (II 1, printed p. 856), so \(\varepsilon(\varpi)\) is a
primitive \(r\)-th root of unity. Its hypothesis is that some
\(\alpha_i\) is not divisible by \(r\). This holds exactly when some
partial sum \(\alpha_1 + \dots + \alpha_i\) is not divisible by \(r\),
that is, when \(\varepsilon(\varpi)^{\alpha_1 + \dots + \alpha_i} \ne 1\);
the proof in the source uses the partial sum. The statement here allows
any unramified \(\varepsilon\) and any \(e \ge 1\), but it requires
\(d \ge 0\) prime to \(e\). It does not cover exponents \(d\) with
\(\gcd(d, e) > 1\), nor negative \(d\).

## Proof

Write \(a = \alpha_1 + \dots + \alpha_i\) and let
\(\beta = (\alpha_{i+1}, \dots, \alpha_t, \alpha_1, \dots, \alpha_i)\)
(`rotateShape α i`). For any block shape \(\gamma\) of \(s\), write
\(f_\gamma\) for the characteristic function of
\(\zeta^{sd} I_{\gamma^e}\). The proof follows the source: it shows
\(D(f_\beta) = \varepsilon(\varpi)^{-a} D(f_\alpha)\) and
\(D(f_\beta) = D(f_\alpha)\).

**Determinants.** The matrix of \(\zeta\) is
\(\mathrm{diag}(1, \dots, 1, \varpi)\) times the permutation matrix of the
rotation of \(\{0, \dots, m\}\) (`coe_iwahoriRotation_eq`). Hence
\(\det \zeta = (-1)^m \varpi\) (`det_iwahoriRotation`,
`det_iwahoriRotation_unit`), and
\(\varepsilon(\det \zeta) = \varepsilon(\varpi)\) because
\(\varepsilon(-1) = 1\) (`character_det_iwahoriRotation`). An element of
\(GL_{m+1}(\mathfrak o)\) is the image of an integral invertible matrix, so
its determinant is a unit of \(\mathfrak o\) and has multiplicative
valuation one (`valuation_det_of_mem_Kint`). In
particular \(\varepsilon(\det k) = 1\) for \(k\) in any \(I_\gamma\).

**Cells.** Let
\(\lambda : I_{(s)^e} \to GL_s(k)^e\) be the reduction to the \(e\)
diagonal blocks (`blockLeviReduction`). Let \(N\) be its kernel, viewed
in \(GL_{m+1}(F)\) (`blockKernel`). The first congruence subgroup
\(J^1\) of \(I_{(s)^e}\) reduces into the unipotent radical of
\(P_{(s)^e}(k)\), which is the kernel of the Levi projection. So
\(J^1 \subseteq N\) (`J1_le_blockKernel`). Since \(J^1\) is open
(`J1Open`), \(N\) is an open subgroup (`blockKernelOpen`). It is closed and
contained in the compact group \(I_{(s)^e}\), so it is compact
(`isCompact_blockKernel`). For \(w \in I_{(s)^e}\), `cellIndicator`
is the characteristic function of \(\zeta^{sd} w N\), the left translate of
`subgroupIndicator` of \(N\). By `mem_blockKernel_cell_iff` and
`cellIndicator_apply`, it takes the value \(1\) at \(x\) exactly when
\(\zeta^{-sd} x \in I_{(s)^e}\) and \(\lambda(\zeta^{-sd} x) = \lambda(w)\).
So it depends only on \(\lambda(w)\) (`cellIndicator_congr`). Since
\(\lambda\) is surjective, each \(q \in GL_s(k)^e\) has a chosen preimage
\(w_q\) (`pre`, `pre_spec`). Put \(\Phi(q) = D(\text{cell of } w_q)\).

**Decomposition.** `shapeSum d γ` is the sum of the cells of \(w_q\) over
the tuples \(q\) with every entry in \(P_\gamma(k)\). `shapeSum_apply`
shows that it is \(f_\gamma\). If \(\zeta^{-sd} x \in I_{(s)^e}\), exactly
one cell contains \(x\), namely the one for
\(q = \lambda(\zeta^{-sd} x)\). This \(q\) lies in \(P_\gamma(k)^e\)
exactly when \(\zeta^{-sd} x \in I_{\gamma^e}\)
(`mem_J0_repeatShape_iff`). Otherwise no cell contains \(x\), and
\(\zeta^{-sd} x \notin I_{\gamma^e}\) because
\(I_{\gamma^e} \subseteq I_{(s)^e}\) (`J0_repeatShape_le_blockRepeat`). By
linearity, \(D(f_\gamma)\) is the sum of \(\Phi(q)\) over
\(q \in P_\gamma(k)^e\). In particular \(f = f_\alpha\).

**Twisted invariance.** Let \(\rho\) be the \(d\)-th power of the cyclic
rotation of \(\{0, \dots, e - 1\}\). For \(y \in I_{(s)^e}\), the element
\(k = \zeta^{sd} y \zeta^{-sd}\) lies in \(I_{(s)^e}\)
(`iwahoriRotation_pow_mul_conj_mem_J0_repeatShape_iff`), and
\(\lambda(k) = \lambda(y) \circ \rho\) (`blockLeviReduction_rotation_pow`).
Since \(\zeta^{-sd} k^{-1} x k = y^{-1} (\zeta^{-sd} x) k\), the function
\(x \mapsto (\text{cell of } w)(k^{-1} x k)\) is the cell of
\(y w k^{-1}\) (`cellIndicator_conj`). As \(\varepsilon(\det k^{-1}) = 1\),
\(D\) takes the same value on both. With \(\lambda(y) = x^{-1}\) this gives
\[
  \Phi\bigl(x^{-1} q\, (x \circ \rho)\bigr) = \Phi(q)
\]
for all \(x, q \in GL_s(k)^e\). The permutation \(\rho\) is conjugate to
the rotation (`isConj_finRotate_pow`). For \(e = 1\) both are the
identity. For \(e \ge 2\) the rotation is a cycle of order \(e\), so,
\(d\) being prime to \(e\), \(\rho\) is a cycle with the same support.

**Equality of the two sums.** The block sizes of \(\beta\) are a
permutation of those of \(\alpha\) (`rotateShape_size_perm`). So
`parabolicIntersectionPermutation` gives
\(|P_\alpha(k)| = |P_\beta(k)|\), and \(P_\alpha(k)\) and \(P_\beta(k)\)
meet every conjugacy class of \(GL_s(k)\) in the same number of elements.
The finite group \(GL_s(k)\) is given the `Fintype` structure
`instFintypeResidueGL`, obtained from finiteness of \(k\).
`cyclicTwistedSubgroupSum` then shows that the sums of \(\Phi\) over
\(P_\alpha(k)^e\) and \(P_\beta(k)^e\) agree, so
\(D(f_\alpha) = D(f_\beta)\).

**Conjugation by \(\zeta^a\).** By `rotatedBlockParahoric`,
\(\zeta^a g \zeta^{-a} \in I_{\beta^e}\) exactly when
\(g \in I_{\alpha^e}\). Since \(\zeta^a\) commutes with \(\zeta^{sd}\),
\(f_\beta(x) = f_\alpha(\zeta^{-a} x \zeta^a)\) for all \(x\). The
hypothesis on \(D\) for \(g = \zeta^{-a}\) gives
\[
  D(f_\beta) = \varepsilon(\det \zeta)^{-a} D(f_\alpha)
  = \varepsilon(\varpi)^{-a} D(f_\alpha).
\]
Together with \(D(f_\alpha) = D(f_\beta)\), this gives
\((1 - \varepsilon(\varpi)^{-a}) D(f_\alpha) = 0\). Since
\(\varepsilon(\varpi)^a \ne 1\), \(D(f) = D(f_\alpha) = 0\).

### Comparison with the source's proof

The source indexes its cells by the classes \(A \in I'/I'_1\), where
\(I' = I_{(n/e)^e}\) and \(I'_1\) is the preimage of the unipotent radical
of the standard parabolic subgroup of type \((n/e)^e\). It identifies
\(I'/I'_1\) with \(GL(n/e, \mathbb F_q)^e\). Here the cells are the cosets
of the kernel \(N\) of \(\lambda\). The module proves only
\(J^1 \subseteq N\), which suffices for openness, and does not identify
\(N\) with \(I'_1\). The source writes \(f^{d,e}_\alpha\) as
\(\mathrm{mes}(I_{\alpha^e})^{-1}\) times the sum of the cell indicators
\(f^{d,e}_A\), \(A \in I_{\alpha^e}/I'_1\), groups the cells by orbits of
\(K_L\), and counts each orbit through the conjugacy classes of
\(GL(n/e, \mathbb F_q)\). For \(\beta\) the factor is
\(\mathrm{mes}(I_{\beta^e})^{-1}\), and the comparison uses
\(\mathrm{mes}(I_{\alpha^e}) = \mathrm{mes}(I_{\beta^e})\) together with
\(|P(\alpha, \mathbb F_q)| = |P(\beta, \mathbb F_q)|\) and the class
counts (1). Here the indicators are unscaled: \(f_\gamma\) is written
directly as a finite sum of cell indicators, no measure enters, and the
orbit count is supplied by `cyclicTwistedSubgroupSum`. Waldspurger takes the argument from Hales
(\[Ha\], Lemme 3.5: T. Hales, *Unipotent representations and unipotent
classes in SL(n)*, preprint).

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, Canad. J. Math. 43 (1991), no. 4,
852–896:
II 1–II 2 (printed pp. 856–857), IV 1 (printed p. 862) and V 7 (printed
pp. 872–873).
