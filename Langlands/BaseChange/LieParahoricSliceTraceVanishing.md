# Traces on determinant slices of a Lie parahoric order

## Statement

Let \(F\) be a nonarchimedean local field with valuation ring
\(\mathfrak o\), uniformizer \(\varpi\) and absolute value \(|\cdot|\),
let \(n = m + 1\), and let \(\alpha\) be a block shape of \(n\). Write
\(I_\alpha\) for the standard parahoric subgroup `rotationParahoric hπ α`
of \(G = \mathrm{GL}_n(F)\), the subgroup `J0 F (blkOf α)` of invertible
\(g\) with \(g\) and \(g^{-1}\) in the order \(\operatorname{Lie} I_\alpha\)
(the predicate `InOrd (blkOf α)`). For an integer \(a\), the
*determinant slice* of the Lie parahoric order is

\[
S_{\alpha,a} = \{x \in G : x \in \operatorname{Lie} I_\alpha,\
|\det x| = |\varpi|^a\}.
\]

`LieParahoricSliceTraceVanishingStatement` says: let \(\rho\) be an
admissible complex representation of \(G\) on a space \(V\), \(\mu\) a
Haar measure on \(G\), and suppose that \(\rho\) has no nonzero vector
fixed by \(I_\alpha\), that is, the space `fixedVectors ρ (rotationParahoric hπ α)`
has dimension \(0\). Then for every integer \(a\) and every
Schwartz–Bruhat function \(f\) on \(G\) equal to the characteristic
function of \(S_{\alpha,a}\), the character of \(\rho\) (the distribution
`Character.distribution μ ρ hρ`, the trace of
\(\rho(f) = \int_G f(g)\rho(g)\,d\mu(g)\)) vanishes at \(f\).

The theorem `lieParahoricSliceTraceVanishing` proves this. The statement
takes as a hypothesis a Schwartz–Bruhat function with the values of the
characteristic function of \(S_{\alpha,a}\); it does not prove that this
set is compact and open.

## Source

This is the case \(\alpha \ne (1, \dots, 1)\) of Waldspurger's lemma V 10
(*Sur les intégrales orbitales tordues pour les groupes linéaires : un
lemme fondamental*, Canad. J. Math. 43 (1991), printed pp. 874–875),
which says \(\operatorname{trace} \mathrm{St}(f^X_\alpha) = 0\) for such
\(\alpha\), and whose proof treats this case "comme en V 9" (V 9, printed p. 874). There
\(f_\alpha\) (IV 2, printed p. 862) is the characteristic function of
\(G \cap \operatorname{Lie} I_\alpha\) divided by \(\operatorname{mes}(I_\alpha)\),
and \(f^X_\alpha(g) = X^{\operatorname{val} \det g} f_\alpha(g)\). The
source reads identities in \(f^X_\alpha\) coefficientwise in \(X\): the
coefficient of \(X^a\) is \(\operatorname{mes}(I_\alpha)^{-1}\) times the
characteristic function of \(S_{\alpha,a}\). By linearity, the vanishing
of all coefficients is the conclusion of the theorem for every \(a\).

The source applies the lemma to the Steinberg representation. The
theorem here assumes only that the \(I_\alpha\)-fixed space is zero, over
any nonarchimedean local field. The Library supplies this hypothesis in a
narrower setting. Over a \(p\)-adic field (the binder `PadicField p`), the
theorem `aubertTrivialParahoricFixed` proves that the fixed space is zero
for every shape other than \((1, \dots, 1)\), when the class of the
finite-length representation is the image of the trivial line under the
Library's alternating induction–Jacquet operator
`Aubert.alternatingOperator`. Fields of positive characteristic, such as
Laurent series over a finite field, lie in the scope of the theorem here
but outside the scope of `aubertTrivialParahoricFixed`.

## Proof

**Left invariance.** Let \(k \in I_\alpha\). The order
\(\operatorname{Lie} I_\alpha\) is closed under multiplication
(`InOrd.mul`), and \(k\) and \(k^{-1}\) lie in it, so \(kx\) lies in
\(\operatorname{Lie} I_\alpha\) exactly when \(x\) does. The subgroup
\(I_\alpha\) lies in \(\mathrm{GL}_n(\mathfrak o)\) (`J0_le_Kint`), so
\(\det k\) is a unit of \(\mathfrak o\) and \(|\det kx| = |\det x|\)
(`LieParahoricSliceTraceVanishing.valuation_det_of_mem_Kint`). Hence
\(kx \in S_{\alpha,a}\) exactly when \(x \in S_{\alpha,a}\)
(`LieParahoricSliceTraceVanishing.slice_mul_iff`), and \(f(kx) = f(x)\).
Right invariance under the trivial subgroup is automatic, so \(f\) lies
in `TestFunction.biInvariant` for \(I_\alpha\) on the left.

**Trace.** For a test function left invariant under an open subgroup
\(K\), the image of \(\rho(f)\) lies in the \(K\)-fixed vectors, and the
character at \(f\) is the trace of \(\rho(f)\) on that finite-dimensional
space (`Character.distribution_eq_fixedVectors`). With \(K = I_\alpha\)
this space is zero, so the trace is \(0\).
