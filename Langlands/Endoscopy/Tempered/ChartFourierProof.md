# Eventual Fourier invariance in an equivariant chart

`Langlands.Endoscopy.Tempered.chartFourier` proves
[`ChartFourierStatement`](ChartFourierStatement.md). For a fixed chart \(e\)
and conjugation invariant distribution \(\Theta\), the proof constructs one
extension \(Q\) that works for every sequence of nonzero scalars tending to
zero. The key to uniformity is a common compact bound on the supports of
the Fourier transforms of the tests.

## A single extension

Write \(U=e.\mathrm{source}\) and let \(W\) be the complex vector space of
Schwartz–Bruhat tests supported in \(U\). By
[`GermDilation.transport`](GermDilationProof.md), each \(\varphi\in W\)
has a group test \(B\varphi\) with `InChart e φ (B φ)`. This condition
specifies its value at every point. On the target the value is
\(\varphi(e^{-1}(x))\), and elsewhere it is zero. This proves both
linearity of \(B\) and uniqueness of the transported test.

Let \(T=\mathtt{pairingFourierSB}\) for the given character, form and Haar
measure. Applying `exists_pos_bicharacterFourier_bicharacterFourier` to
the self-dual bicharacter of the pairing gives
\[
  T^2 f(y)=c f(-y), \qquad c>0.
\]
Thus \(T\) is injective, and \(T^4=c^2\mathrm{id}\) gives the preimage
\(c^{-2}T^3 f\) of any test \(f\). The restriction \(T|_W\) admits a linear
left inverse \(r\) defined on all tests on \(Y\). Since distributions here
are algebraic linear functionals, we may take
\(Q=\Theta\circ B\circ r\). Every pair `InChart e φ b` then satisfies
\(Q(T\varphi)=\Theta(b)\).

## Controlling both supports

Fix a sequence \(t_n\to 0\) in \(F\) with each \(t_n\ne 0\), and compact
sets \(K\subseteq G\), \(C\subseteq Y\). Write \(D_s f(y)=f(sy)\), which
is `scalarDilation s⁻¹ f` in Lean. Then \(R_n(f)=Q(D_{t_n} f)\).
For any \(f\) with \(\operatorname{supp}(Tf)\subseteq C\), choose
\(\varphi\) with \(T\varphi=D_{t_n}f\). Evaluating \(T^2\varphi\) at
\(-y\) and using `pairingFourierSB_scalarDilation` expresses
\(c\varphi(y)\) as the Haar scaling factor times \(Tf(t_n^{-1}(-y))\).
Hence
\[
  \varphi(y)\ne 0 \quad\Longrightarrow\quad
  z=t_n^{-1}(-y)\in C,\qquad y=t_n(-z).
\]

The conditions \(s(-z)\in U\) and \(g^{-1}\cdot(s(-z))\in U\) define an
open set of triples \((s,g,z)\) containing \(\{0\}\times K\times C\).
Indeed the action fixes zero because it commutes with scalar multiplication
by zero. The tube lemma gives a neighborhood of zero in \(F\) on which
both conditions hold for every \((g,z)\in K\times C\). Thus for all
sufficiently large \(n\), both \(\varphi\) and \(\varphi\circ a_g\) are
supported in \(U\), where \(a_g(y)=g\cdot y\). The threshold works for
all the indicated \(g\) and \(f\).

## Equivariance on overlaps

Set \(b=B\varphi\) and \(j_g(x)=gxg^{-1}\). If \(b(j_g(x))\ne 0\),
then \(j_g(x)=e(w)\) with \(\varphi(w)\ne 0\). The two support bounds
put both \(w\) and \(g^{-1}\cdot w\) in \(U\), so overlap equivariance
gives \(x=e(g^{-1}\cdot w)\). This places the support of \(b\circ j_g\)
in the target. For \(x=e(y)\) with \(y\in U\), injectivity on \(U\) now
gives \(y=g^{-1}\cdot w\) in the nonzero case. Conversely, if
\(\varphi(g\cdot y)\ne 0\), equivariance applies directly at \(y\).
Consequently \(B(\varphi\circ a_g)=b\circ j_g\), including at zeros.

Changing variables by \(a_g\) in the Fourier integral uses preservation
of the measure and the pairing to give
\(T(\varphi\circ a_g)=(T\varphi)\circ a_g\). Since \(a_g\) also commutes
with scalar multiplication, conjugation invariance gives
\[
 R_n(f\circ a_g)=Q(T(\varphi\circ a_g))
 =\Theta(b\circ j_g)=\Theta(b)=R_n(f).
\]

For a fixed \(g,f\), take \(K=\{g\}\) and \(C=\operatorname{supp}(Tf)\),
which is compact since \(Tf\) is a Schwartz–Bruhat test. For a compact
open additive subgroup \(L\), `bicharacterFourier_eq_zero` gives
\(\operatorname{supp}(Tf)\subseteq L^\perp\) for every \(f\) in
`latticeInvariantTests L`. The annihilator \(L^\perp\) is compact by
`IsSelfDualBicharacter.isCompact_annihilator_compactOpen`. Taking
\(C=L^\perp\) gives the second conclusion with one threshold for the
whole level and the whole compact set \(K\).
