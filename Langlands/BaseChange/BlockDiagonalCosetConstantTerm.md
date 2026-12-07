# Constant terms of characteristic functions of entrywise-defined cosets

`Langlands.BaseChange.BlockDiagonalCosetConstantTerm` proves
`blockDiagonalCosetConstantTerm : BlockDiagonalCosetConstantTermStatement` (one universe `u`,
the universe of the ring or field). It evaluates the constant term along a standard block
parabolic subgroup, without the average over \(K\), of the characteristic function of a set
\(S = \{x \mid a x b \in J\}\), \(J\) an open subgroup, when \(S\) contains the block-diagonal
part of each of its elements. It also gives a source of such sets: those cut out by conditions on
the individual entries of \(x\) and of \(x^{-1}\) that each allow the entry \(0\). This is the
second step of Waldspurger's proof of his lemma IV 3 (i), the equivalence of conditions (i) and
(ii) in formula (2).

## Setting

- \(B\) is a block shape of \(n\) (`GeneralLinear.BlockShape n`). For a commutative ring \(R\),
  \(P = LU\) is the standard upper block parabolic subgroup of \(GL_n(R)\): \(L\) is the Levi
  `B.Levi R` (a product of the \(GL_{B_i}(R)\)), included block-diagonally by
  `B.leviEmbedding R`, and \(U\) is the unipotent radical `B.unipotentRadical R`, a subgroup of
  `B.parabolic R`.
- `BlockDiagonalCoset.BlockDiagonalClosed B S` says that \(\ell u \in S\) with \(\ell \in L\)
  and \(u \in U\) implies \(\ell \in S\).
- `BlockDiagonalCoset.entrywiseSet A A'`, for families of subsets \(A_{pq}, A'_{pq} \subseteq R\)
  indexed by \(1 \le p, q \le n\), is the set of \(x \in GL_n(R)\) with \(x_{pq} \in A_{pq}\)
  and \((x^{-1})_{pq} \in A'_{pq}\) for all \(p, q\).
- Over a nonarchimedean local field \(E\) (`IsNonarchimedeanLocalField E`),
  `ParahoricCosetConstantTerm.radicalConstantTerm E B ψ` is the constant term without the
  average over \(K\),
  \[
  c(\psi)(\ell) = \delta_P(\ell)^{1/2} \int_U \psi(\ell u)\,du ,
  \]
  for the Haar measure `standardRadicalHaar E B` on \(U\) giving \(U \cap GL_n(\mathfrak o_E)\)
  volume one; \(\delta_P^{1/2}\) is `(LocalFieldData.ofInstances E).leviHalfModulus B`.
  The real number `(standardRadicalHaar E B).real X` is the volume of \(X\).

## Statement

`BlockDiagonalCosetConstantTermStatement` is the conjunction of two parts.

1. **Entrywise sets.** For every commutative ring \(R\), block shape \(B\) and families
   \(A, A'\) of subsets of \(R\) with \(0 \in A_{pq}\) and \(0 \in A'_{pq}\) for all \(p, q\),
   the set `entrywiseSet A A'` is closed under block-diagonal parts.
2. **Constant term.** Let \(J\) be an open subgroup of \(GL_n(E)\), \(a, b \in GL_n(E)\) such that
   \(S = \{x \mid a x b \in J\}\) is closed under block-diagonal parts, and \(\psi\) a
   Schwartz–Bruhat function on \(GL_n(E)\) equal to the characteristic function of \(S\). Then
   for \(\ell \in L\)
   \[
   c(\psi)(\ell) =
   \begin{cases}
   \delta_P(\ell)^{1/2}\, \operatorname{mes}\{u \in U \mid b^{-1} u b \in J\}
     & \text{if } a \ell b \in J,\\
   0 & \text{otherwise.}
   \end{cases}
   \]

The `if` is decided classically. The hypothesis on \(\psi\) only identifies \(\psi\) with the
characteristic function; such a Schwartz–Bruhat function exists because \(S = a^{-1} J b^{-1}\)
is compact open whenever \(J\) is, but part 2 does not need this.

## Proof

**Part 1** (`blockDiagonalClosed_entrywiseSet`). Let \(\ell u \in S\). In the parabolic group,
\(g = \ell u\) has Levi projection \(\ell\), and \(g^{-1}\) has Levi projection \(\ell^{-1}\),
because the projection `B.leviProjection R` is a homomorphism that is the identity on the Levi
and trivial on \(U\). The lemma `leviEmbedding_leviProjection_mem` shows that the block-diagonal
part of a parabolic element \(g\) has its entries in \(A\) when \(g\) does and every \(A_{pq}\)
contains \(0\): writing the indices \(p, q\) through `B.indexEquiv` as positions in blocks
\(i, j\), a diagonal-block entry (\(i = j\)) of the block-diagonal part equals the corresponding
entry of \(g\) (`BlockShape.leviProjection_apply` and `leviEmbedding_apply_same`), and an
off-diagonal-block entry is \(0\) (`leviEmbedding_apply_ne`). Applied to \(g\) with \(A\) and to
\(g^{-1}\) with \(A'\), this gives \(\ell \in S\).

**Part 2** (`radicalConstantTerm_indicator`). Unfold \(c(\psi)(\ell)\) with
`radicalConstantTerm_apply`.

- If \(a \ell b \in J\), then for \(u \in U\)
  \[
  a (\ell u) b = (a \ell b)(b^{-1} u b),
  \]
  so \(a \ell u b \in J\) if and only if \(b^{-1} u b \in J\) (`Subgroup.mul_mem_cancel_left`).
  Hence \(u \mapsto \psi(\ell u)\) is the indicator of \(\{u \mid b^{-1} u b \in J\}\), a
  measurable set because it is the preimage of the open set \(J\) under a continuous map. The
  integral of this indicator is the volume of the set (`integral_indicator_const`).
- If \(a \ell b \notin J\), then \(\psi(\ell u) = 0\) for every \(u\): otherwise
  \(\ell u \in S\), so \(\ell \in S\) by closure under block-diagonal parts, a contradiction. The
  integral vanishes.

## Relation to the source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires: un lemme
fondamental*, Canad. J. Math. 43 (1991), IV 1 and IV 3, proof of the lemma, formula (2) (printed pp. 862–864). The
proof computes \(f_w(\ell) = \delta_P(\ell)^{1/2} \int_U f^{d,e}_\alpha(w^{-1} \ell u w)\,du\),
where \(f^{d,e}_\alpha\) is \(\operatorname{mes}(I_\beta)^{-1}\) times the characteristic
function of \(\zeta^{nd/e} I_\beta\) (IV 1). Here \(\beta = \alpha^e\), \(I_\beta\) is the
parahoric subgroup of type \(\beta\), and \(\zeta = \begin{pmatrix} 0 & 1 \\ \varpi & 0
\end{pmatrix}\) (identity block of size \(n-1\), \(\varpi\) a uniformizer) generates the
normalizer of the Iwahori subgroup modulo the Iwahori subgroup. The proof shows that, for
\(\ell \in L\) and \(u \in U\), \(w^{-1} \ell u w \in \zeta^{nd/e} I_\beta\) is equivalent
to two conditions on the \(w\)-translates \(L_i\) of the lattice chain of \(\beta\) (I 7):
\(\ell\) maps each \(L_i\) onto \(L_{i+dt(\alpha)}\), and \(u L_i = L_i\) for all \(i\)
(formula (2)). That proof uses
the projections onto the blocks and a comparison of lattice indices through \(|\det \ell|\).

Part 2 is this equivalence for an arbitrary open subgroup \(J\) and coset representatives
\(a, b\), with closure under block-diagonal parts as the hypothesis. Then
\(\{u \mid b^{-1} u b \in J\}\) plays the role of the stabilizer of the lattices. With
\(J = I_\beta\), \(b = w\) and \(a = \zeta^{-nd/e} w^{-1}\), the set \(S\) is
\(w \zeta^{nd/e} I_\beta w^{-1}\). Part 1 replaces the lattice-index argument: \(S\) is cut out by
lower bounds on the valuations of the entries of \(x\) and of \(x^{-1}\), and every such bound
allows the entry \(0\). The Lean file proves only parts 1 and 2. It does not
- show that \(w \zeta^{nd/e} I_\beta w^{-1}\) is entrywise;
- compute \(L \cap S\) or the volume \(\operatorname{mes}\{u \mid b^{-1} u b \in J\}\);
- assemble the rest of lemma IV 3 (i).

The source assumes characteristic zero. Part 2 holds over every nonarchimedean local field, and
part 1 over every commutative ring.
