# Traces on determinant slices of the Iwahori order

## Statement

Let \(F\) be a nonarchimedean local field with valuation ring
\(\mathfrak o\), maximal ideal \(\mathfrak p\), uniformizer \(\varpi\) and
absolute value \(|\cdot|\). Let \(n = m + 1\) and \(G = \mathrm{GL}_n(F)\).
Write \(I\) for the standard Iwahori subgroup `rotationParahoric hπ I`
with `I = BlockShape.singletons (m + 1)`, the subgroup `J0 F (blkOf I)`.
Its order \(\operatorname{Lie} I\) (the predicate `InOrd (blkOf I)`)
consists of the integral matrices whose entries below the diagonal lie in
\(\mathfrak p\) (`IwahoriSliceTrace.inOrd_singletons_iff`). Let \(\zeta\)
be `iwahoriRotation hπ m`, the matrix with ones on the superdiagonal,
\(\varpi\) in the lower left corner and zeros elsewhere. For an integer
\(a\) the *determinant slice* of the Iwahori order is

\[
S_a = \{x \in G : x \in \operatorname{Lie} I,\ |\det x| = |\varpi|^a\}.
\]

`IwahoriSliceTraceStatement` says: let \(\rho\) be an admissible complex
representation of \(G\) and \(\mu\) a Haar measure on \(G\). Suppose that

1. the space of \(I\)-fixed vectors of \(\rho\) has dimension \(1\);
2. for every other block shape \(\beta\) of \(n\), the space of vectors
   fixed by the standard parahoric subgroup `rotationParahoric hπ β` is
   zero;
3. the character of \(\rho\) takes the value \((-1)^m\) at
   `normalizedRotationTest hπ I μ 1`, the characteristic function of
   \(\zeta I\) divided by \(\operatorname{mes}(I)\).

Then for every integer \(a\) and every Schwartz–Bruhat function \(f\) on
\(G\) equal to the characteristic function of \(S_a\), the character of
\(\rho\) at \(f\) (the distribution `Character.distribution μ ρ hρ`, the
trace of \(\rho(f) = \int_G f(g)\rho(g)\,d\mu(g)\)) is
\(\operatorname{mes}(I)\) if \(a \ge 0\) and \(0\) if \(a < 0\).

The theorem `iwahoriSliceTrace` proves this. The statement takes as a
hypothesis a Schwartz–Bruhat function with the values of the
characteristic function of \(S_a\). It does not prove that \(S_a\) is
compact and open, but its proof deduces from the compact support of
\(f\) that \(S_a\) is compact.

## Source

This is the case \(\alpha = (1, \dots, 1)\) of Waldspurger's lemma V 10
(*Sur les intégrales orbitales tordues pour les groupes linéaires : un
lemme fondamental*, Canad. J. Math. 43 (1991), printed pp. 874–877),
which says \(\operatorname{trace} \mathrm{St}(f^X_\alpha) = (1 - X)^{-1}\)
for this \(\alpha\). There \(f_\alpha\) (IV 2, printed p. 862) is the
characteristic function of \(G \cap \operatorname{Lie} I_\alpha\) divided
by \(\operatorname{mes}(I_\alpha)\), and
\(f^X_\alpha(g) = X^{\operatorname{val} \det g} f_\alpha(g)\). As the
remark after the lemma says, the identity is read coefficientwise in
\(X\). The coefficient of \(X^a\) in \(f^X_\alpha\) is
\(\operatorname{mes}(I)^{-1}\) times the characteristic function of
\(S_a\), and the coefficient of \(X^a\) in \((1 - X)^{-1}\) is \(1\) for
\(a \ge 0\) and \(0\) for \(a < 0\). By linearity, this is the conclusion
of the theorem for every \(a\).

The source applies the lemma to the Steinberg representation
\(\mathrm{St}\). The theorem here takes as hypotheses the three
properties listed above. The proof of lemma V 9 (printed p. 874) records
the first two for \(\mathrm{St}\): its \(I\)-fixed space is a line and
its fixed space under every other standard parahoric subgroup is zero.
The third is the value \(z = (-1)^{n-1}\) computed there. Over a
\(p\)-adic field (the binder `PadicField p`), the Library statement
`SteinbergParahoricRotationTraceStatement` gives this third value for
its Steinberg representation: its value at the singleton shape and
\(k = 1\) is \((-1)^m\).

The source proves V 10 differently. It realizes \(\mathrm{St}\) inside the
representation induced from the Borel subgroup and computes the action
on the \(I\)-fixed line by an Iwasawa decomposition and a sum over the
Weyl group. The proof below uses only the three hypotheses. It combines
an inclusion–exclusion over the diagonal entries with the rotation by
\(\zeta\).

## Proof

For a set \(T\) of indices write \(S_{a,T}\) for the set of
\(x \in S_a\) whose diagonal entries \(x_{jj}\), \(j \in T\), lie in
\(\mathfrak p\) (`IwahoriSliceTrace.slice π a T`), so that
\(S_{a,\varnothing} = S_a\). Write \(D(h)\) for the character of \(\rho\)
at a test function \(h\).

**Topology.** Each \(S_{a,T}\) is stable under right multiplication by
\(I\) (`mul_mem_slice_iwahori_right`), so it is open and closed
(`isClopen_slice`). It is contained in \(S_a\) (`slice_subset_empty`), so
it is compact when \(S_a\) is. The set \(S_a\) lies in the support of
\(f\), so it is compact and \(f\) is the characteristic function
`sliceFun` of \(S_a\).

**Negative \(a\).** An integral matrix has \(|\det x| \le 1\)
(`val_det_le_one`), so \(S_a\) is empty for \(a < 0\)
(`slice_eq_empty_of_neg`). Then \(f = 0\) and \(D(f) = 0\).

**The case \(a = 0\).** An element of \(\operatorname{Lie} I\) whose
determinant is a unit has its inverse in \(\operatorname{Lie} I\)
(`CyclicInductionLieParahoricShift.mem_J0_iff_inOrd`). Every element of
\(I\) has a unit determinant (`valuation_det_of_mem_J0`). Hence
\(S_0 = I\) (`mem_slice_zero_iff`). The character at the characteristic
function of \(I\) is \(\operatorname{mes}(I)\) times the dimension of the
\(I\)-fixed space (`Character.distribution_subgroupIndicator`). This
dimension is \(1\), so \(D(1_{S_0}) = \operatorname{mes}(I)\).

**Inclusion–exclusion.** Let \(a \ge 1\). Then
\(\sum_T (-1)^{|T|} 1_{S_{a,T}} = 0\) (`sum_sliceFun_eq_zero`). Let
\(x \in S_a\) and let \(E\) be the set of \(j\) with
\(x_{jj} \in \mathfrak p\). The sum at \(x\) is
\(\sum_{T \subseteq E} (-1)^{|T|}\), which vanishes unless \(E\) is empty.
If \(E\) is empty, then \(x\) is upper triangular modulo \(\mathfrak p\)
with unit diagonal entries. So \(\det x\) is a unit (`val_det_eq_one`),
which contradicts \(a \ge 1\).

**Middle terms.** Let \(T\) be neither empty nor the full set of indices.
Then there is an \(i < m\) such that exactly one of \(i\) and \(i + 1\)
lies in \(T\) (`exists_boundary`). Let \(P_i\) be the standard parahoric
subgroup of the block shape `adjShape i`, whose only block of size two is
\(\{i, i+1\}\). In its order every entry below the diagonal other than
\((i + 1, i)\) lies in \(\mathfrak p\)
(`lowExcept_of_inOrd_adjShape`). If \(i \in T\) and \(i + 1 \notin T\),
then \(S_{a,T}\) is stable under left multiplication by \(P_i\)
(`mul_mem_slice_left`). If \(i \notin T\) and \(i + 1 \in T\), it is
stable under right multiplication by \(P_i\) (`mul_mem_slice_right`).
The shape `adjShape i` is not the singleton shape
(`adjShape_ne_singletons`), so \(\rho\) has no nonzero \(P_i\)-fixed
vector. On the left, the image of \(\rho(1_{S_{a,T}})\) lies in that
zero space (`distribution_eq_zero_of_left`). On the right, the function
\(1_{S_{a,T}}\) equals its convolution with the normalized indicator of
\(P_i\), whose operator kills \(V\) (`distribution_eq_zero_of_right`). In
both cases \(D(1_{S_{a,T}}) = 0\) (`distribution_sliceFun_eq_zero`).

**Rotation term.** For every \(y \in G\), \(\zeta y \in S_{a+1,T_0}\)
exactly when \(y \in S_a\), where \(T_0\) is the full set of indices
(`iwahoriRotation_mul_mem_slice_iff`): left multiplication by \(\zeta\)
moves each row up by one and puts \(\varpi\) times the first row last,
and \(|\det \zeta| = |\varpi|\). So \(1_{S_{a+1,T_0}}\) is the left
translate of \(1_{S_a}\) by \(\zeta\). The element \(\zeta\) normalizes
\(I\) (`iwahoriRotation_mem_normalizer`), so \(\rho(\zeta)\) preserves
the \(I\)-fixed line and acts on it by a scalar. The function
\(1_{S_a}\) is left invariant under \(I\)
(`mul_mem_slice_iwahori_left`), so the image of \(\rho(1_{S_a})\) lies in
that line. Hence the character at the translate is the scalar times
\(D(1_{S_a})\). The scalar is the character at the translate of the
normalized indicator of \(I\), which is
`normalizedRotationTest hπ I μ 1` (`distribution_leftTranslate_of_finrank_eq_one`).
By hypothesis 3,
\(D(1_{S_{a+1,T_0}}) = (-1)^m D(1_{S_a})\) (`distribution_sliceFun_univ`).

**Induction.** Let \(a \ge 0\) and suppose \(S_{a+1}\) is compact. Then
\(S_a\) is compact: it is the preimage of the compact set
\(S_{a+1,T_0}\) under left multiplication by \(\zeta\). Applying \(D\)
to the inclusion–exclusion identity for \(a + 1\) leaves only the terms
\(T = \varnothing\) and \(T = T_0\), where \(|T_0| = m + 1\):

\[
D(1_{S_{a+1}}) + (-1)^{m+1} (-1)^m D(1_{S_a}) = 0,
\]

so \(D(1_{S_{a+1}}) = D(1_{S_a})\). Induction from \(a = 0\) gives
\(D(1_{S_a}) = \operatorname{mes}(I)\) for every \(a \ge 0\)
(`distribution_sliceFun_empty`).
