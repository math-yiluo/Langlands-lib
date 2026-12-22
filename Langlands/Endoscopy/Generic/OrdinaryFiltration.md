# Ordinary Whittaker lattices in exponential coordinates

`OrdinaryFiltrationStatement` is an internal step in applying the local
coefficient argument of AGIKMS, Appendix D.1 and D.3. It generalizes the
construction in `SplitFiltrationStatement` to exponential charts with
specified positive and opposite directions.

Let \(Y\) be a finite dimensional normed space over a nonarchimedean local
field \(F\) of characteristic zero with the indicated norm and topology
hypotheses. Work in an exponential chart \(e\) of a topological group \(G\)
at the identity. The space \(Y\) embeds linearly and topologically and
\(G\) embeds algebraically in a common complete ultrametric algebra, with
the bracket \(b\) represented by commutators. Fix a unitary additive
character \(\psi\), a nondegenerate symmetric pairing \(\beta\), and \(x\in Y\).
The linear map \(d\) represents the skew form
\(\beta(dm,y)=\beta(x,b(m,y))\). An idempotent \(q\) and \(1-q\) are
adjoint for this form, \(q\) kills \(\ker d\), and \(\beta(x,-)\)
vanishes on \(\ker q\).

Take closed subgroups \(U,Q\), a locally constant character \(\chi\) of
\(U\), and a homomorphism \(a:F^\times\to G\). Conjugation by \(a(t)\)
is represented on overlapping chart domains by \(D(t)\). For all \(y\)
in a fixed neighborhood of zero and all \(t\), the conjugate of \(e(y)\)
belongs to \(U\) exactly when \(qy=y\), and to \(Q\) exactly when \(qy=0\).
On \(U\) the inverse character of this conjugate must equal
\(\psi(\beta(-t^{-2}x,y))\), interpreted in complex units.
For \(|t|\le 1\), \(D(t^{-1})\) on the positive direction has norm at
most \(C|t|^2\), and \(D(t)\) on the opposite direction has norm at most
\(C\), for a fixed \(C>0\). Conjugation by \(a(s^n)^{-1}\) contracts
each element of \(U\) to the identity whenever \(|s|<1\).

There are a compact open additive subgroup \(L\) and a nonzero \(s\)
with \(|s|<1\) and \(s^n\to0\). For the annihilator \(B=L^\perp\) under
the pairing character, \(d^{-1}(cB)=cL+\ker d\) for every \(c\ne0\).
With the stated local compactness, disconnectedness, action and measure
data, suppose group Haar and additive Haar agree in every conjugate
chart on sufficiently small compact opens. If a distribution \(R\)
satisfies `OrbitPatch` in dimension \(m\) on \(x+s^n B\) at the
corresponding dilation radii, then `WhittakerLattices` holds at \(x,R,m\)
for \(U,\chi\). This conclusion supplies the stable approximating compact
types and their Fourier phase comparison.
