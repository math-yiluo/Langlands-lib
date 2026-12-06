# Waldspurger's lemma V 8

Let \(F\) be a nonarchimedean local field with ring of integers
\(\mathfrak o\), maximal ideal \(\mathfrak p\), residue field \(k\) and
uniformizer \(\varpi\). Let \(n = m + 1\) and let
\(\zeta \in GL_n(F)\) be Waldspurger's element (IV 1, printed p. 862),
which is `iwahoriRotation`. It has ones on the superdiagonal and
\(\varpi\) in the lower left corner. For a block shape
\(\alpha = (\alpha_1, \dots, \alpha_t)\) of \(n\), the partial sum
\(\alpha_1 + \dots + \alpha_i\) is `α.startN i`. The Lie parahoric order
\(\mathrm{Lie}\, I_\alpha \subset M_n(\mathfrak o)\) consists of the
integral matrices whose entries below the block diagonal of \(\alpha\)
lie in \(\mathfrak p\); membership of a matrix \(X\) is
`InOrd (blkOf α) X`. Equivalently, \(\mathrm{Lie}\, I_\alpha\) is the
preimage under reduction modulo \(\mathfrak p\) of the standard parabolic
subalgebra \(\mathfrak p(\alpha, k) \subset M_n(k)\) of block upper
triangular matrices (`parabolicSubalgebra k α`).

## Statement

`lieParahoricRotationVanishing` proves
`LieParahoricRotationVanishingStatement`. Fix data as follows:

* a block shape \(\alpha\) of \(n = m + 1\) and an integer \(a\);
* a character \(\varepsilon : F^\times \to \mathbb C^\times\) that is
  trivial on the unit group \(\mathfrak o^\times\). In Lean this is the
  condition \(\varepsilon(u) = 1\) whenever `valuation F u = 1`, where
  `valuation F` is the multiplicative valuation of \(F\), whose value
  \(1\) on \(F^\times\) is taken exactly on \(\mathfrak o^\times\);
* an index \(i \le t\) with
  \(\varepsilon(\varpi)^{\alpha_1 + \dots + \alpha_i} \ne 1\);
* a distribution \(D\) on \(GL_n(F)\), that is, a \(\mathbb C\)-linear
  form on Schwartz–Bruhat functions (`Distribution`), with
  \[
    D\bigl(x \mapsto f(g x g^{-1})\bigr) = \varepsilon(\det g)\, D(f)
  \]
  for all \(g\) and \(f\).

Let \(S_a\) be the set of \(x \in GL_n(F) \cap \mathrm{Lie}\, I_\alpha\)
whose determinant has the multiplicative valuation of \(\varpi^a\), that
is, \(\mathrm{val}(\det x) = a\). Then \(D(f) = 0\) for the
characteristic function \(f\) of \(S_a\). In Lean, \(f\) is any
Schwartz–Bruhat function whose value at \(x\) is \(1\) when
`InOrd (blkOf α) x` holds and `valuation F (det x) = valuation F ϖ ^ a`,
and \(0\) otherwise. The theorem does not prove that such a function
exists, that is, that \(S_a\) is compact; it assumes a Schwartz–Bruhat
function with these values.

### Relation to the source

Waldspurger, V 8 (printed p. 873), states for an \(\varepsilon\)-variant
distribution \(D\) on \(G = GL_n(F)\) and \(\alpha \in \mathcal P(n)\)
with some \(\alpha_i\) not divisible by \(r\) that
\(D(f^X_\alpha) = 0\). This is in the setting of II 1 (printed p. 856):
\(F\) has characteristic zero and \(\varepsilon\) is unramified of order
\(r\), so \(\varepsilon(\varpi)\) is a primitive \(r\)-th root of unity.
The functions are those of IV 2 (printed p. 862): \(f_\alpha\) is
\(\mathrm{mes}(I_\alpha)^{-1}\) times the characteristic function of
\(G \cap \mathrm{Lie}\, I_\alpha\). It is not compactly supported, but
its product \(1_a f_\alpha\) with the characteristic function \(1_a\) of
\(\{g : \mathrm{val}(\det g) = a\}\) is, for each \(a \in \mathbb Z\). The
function \(f^X_\alpha : G \to \mathbb C[X, X^{-1}]\) is
\(f^X_\alpha(g) = X^{\mathrm{val}(\det g)} f_\alpha(g)\). Read
coefficientwise in \(X\), the coefficient of \(X^a\) in
\(D(f^X_\alpha)\) is \(D(1_a f_\alpha)\), so \(D(f^X_\alpha) = 0\) says
that \(D(1_a f_\alpha) = 0\) for every \(a\). Now
\(1_a f_\alpha = \mathrm{mes}(I_\alpha)^{-1} \cdot 1_{S_a}\). Since
\(\mathrm{mes}(I_\alpha)\) is positive and finite and \(D\) is
\(\mathbb C\)-linear, \(D(1_a f_\alpha) = 0\) exactly when
\(D(1_{S_a}) = 0\), which is the conclusion here for that \(a\).

By II 2 (printed p. 857), \(D\) is \(\varepsilon\)-variant when
\(D[\mathrm{Ad}(g)f] = \varepsilon(\det g)^{-1} D(f)\). With
\(\mathrm{Ad}(g)f = f(g^{-1} \cdot g)\), this is the displayed condition
for \(g^{-1}\). Some \(\alpha_i\) is not divisible by \(r\) exactly when
some partial sum \(\alpha_1 + \dots + \alpha_i\) is not divisible by
\(r\), that is, when
\(\varepsilon(\varpi)^{\alpha_1 + \dots + \alpha_i} \ne 1\). The
statement here allows any \(\varepsilon\) trivial on
\(\mathfrak o^\times\) and does not assume characteristic zero.

## Proof

Write \(b = \alpha_1 + \dots + \alpha_i\) and let
\(\beta = (\alpha_{i+1}, \dots, \alpha_t, \alpha_1, \dots, \alpha_i)\)
(`rotateShape α i`). Let \(c\) be the multiplicative valuation of
\(\varpi^a\). The source says the proof is similar to that of V 7, with
the orbit count (1) there replaced by a count of adjoint orbits in the
parabolic subalgebras. The Lean proof follows this outline: it shows
\(D(1_{S_a}) = D(f_\beta)\) for the corresponding function \(f_\beta\)
of \(\beta\), and \(D(f_\beta) = \varepsilon(\varpi)^{-b} D(1_{S_a})\).

**Residues.** A matrix over \(F\) is integral (`IntegralMatrixReduction.IsIntegralMatrix`) when
all its entries lie in \(\mathfrak o\); `IntegralMatrixReduction.reduce` reduces it entrywise
modulo \(\mathfrak p\). Reduction is multiplicative on integral matrices
(`IntegralMatrixReduction.reduce_mul`), and on \(GL_n(\mathfrak o)\) it is the reduction map
`red` (`resMat_of_mem_Kint`). A matrix lies in
\(\mathrm{Lie}\, I_\gamma\) exactly when it is integral and its residue
lies in \(\mathfrak p(\gamma, k)\) (`inOrd_iff_resMat_mem`).

**Cells.** For a residue matrix \(A \in M_n(k)\), the cell `cellSet c A`
is the set of integral \(x \in GL_n(F)\) with residue \(A\) and
\(|\det x| = c\). Conjugation by \(k \in GL_n(\mathfrak o)\) carries the
cell of \(A\) onto the cell of \(\bar k A \bar k^{-1}\), where \(\bar k\)
is the reduction of \(k\) (`conj_mem_cellSet_iff`). Each cell is stable
under right multiplication by the principal congruence subgroup
\(1 + \varpi M_n(\mathfrak o)\) (`mul_mem_cellSet`), whose elements have
unit determinant. This subgroup is open, so each cell is open and
closed (`isClopen_of_mul_mem`, `isClopen_cellSet`). The function
`cellFun c A` is the characteristic function of the cell when the cell
is compact, and \(0\) otherwise; conjugation acts on these functions as
on the cells (`pullback_cellFun`).

**Decomposition.** For a block shape \(\gamma\) and a Schwartz–Bruhat
function equal to the characteristic function of
\(\{x \in GL_n(F) \cap \mathrm{Lie}\, I_\gamma : |\det x| = c\}\), every
cell with \(A \in \mathfrak p(\gamma, k)\) is a closed subset of its
compact support, hence compact. The function is therefore the sum of
`cellFun c A` over \(A \in \mathfrak p(\gamma, k)\) (`eq_sum_cellFun`).
Put \(\Phi(A) = D(\texttt{cellFun}\ c\ A)\). Reduction
\(GL_n(\mathfrak o) \to GL_n(k)\) is surjective, and \(\varepsilon\) is
trivial on determinants of elements of \(GL_n(\mathfrak o)\). By the
variance of \(D\) and `pullback_cellFun`, \(\Phi\) is therefore constant
on the orbits of \(GL_n(k)\) acting on \(M_n(k)\) by conjugation.

**Orbit count.** The sizes of \(\beta\) are a permutation of those of
\(\alpha\) (`rotateShape_size_perm`). By
`parabolicSubalgebraIntersectionPermutation`, every adjoint orbit of
\(GL_n(k)\) in \(M_n(k)\) meets \(\mathfrak p(\alpha, k)\) and
\(\mathfrak p(\beta, k)\) in the same number of elements. This is the
equality \(|\gamma \cap \mathfrak p(\alpha, \mathbb F_q)| =
|\gamma \cap \mathfrak p(\beta, \mathbb F_q)|\) that V 8 puts in place of
relation (1) of V 7 (printed p. 873).
A class function on a finite set has the same sum over two subsets that
meet every class in the same number of elements
(`sum_eq_of_card_filter_eq`). Hence
\(\sum_{A \in \mathfrak p(\alpha, k)} \Phi(A) =
\sum_{A \in \mathfrak p(\beta, k)} \Phi(A)\).

**Rotation.** Conjugation by \(\zeta^b\) carries
\(\mathrm{Lie}\, I_\alpha\) onto \(\mathrm{Lie}\, I_\beta\)
(`inOrd_rotateShape_conj_iff`). The proof identifies both orders with
orders of lattice chains (`mulVecLin_mem_order_compositionChain_iff`).
It then uses that \(\zeta^b\) maps each lattice of the chain of
\(\alpha\) onto a lattice of the chain of \(\beta\), with a fixed shift
of index (`rotationUnit_pow_mem_compositionChain_iff_of_jump`,
`compositionJump_rotateShape`). Let
\(f_\beta(x) = f(\zeta^{-b} x \zeta^b)\). Conjugation preserves
determinants, so \(f_\beta\) is the characteristic function of
\(\{x \in GL_n(F) \cap \mathrm{Lie}\, I_\beta : |\det x| = c\}\). By the
decomposition and the orbit count,
\(D(f) = \sum_{\mathfrak p(\alpha, k)} \Phi =
\sum_{\mathfrak p(\beta, k)} \Phi = D(f_\beta)\).

**Conclusion.** The variance of \(D\) for \(g = \zeta^{-b}\) gives
\(D(f_\beta) = \varepsilon(\det \zeta)^{-b} D(f)\). Since
\(\det \zeta = (-1)^m \varpi\) and \(\varepsilon(-1) = 1\),
\(\varepsilon(\det \zeta) = \varepsilon(\varpi)\)
(`CyclicRotationVanishing.character_det_iwahoriRotation`). Hence
\((1 - \varepsilon(\varpi)^{-b}) D(f) = 0\), and
\(\varepsilon(\varpi)^{-b} \ne 1\) gives \(D(f) = 0\).

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, Canad. J. Math. 43 (1991), no. 4,
852–896:
II 1–II 2 (printed pp. 856–857), IV 1–IV 2 (printed p. 862) and V 7–V 8
(printed pp. 872–873).
