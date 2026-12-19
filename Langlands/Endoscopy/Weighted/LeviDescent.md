# Levi descent of a weighted Lie integral through a parabolic

Source: J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.4, p. 146 after (4) to p. 147. There, for each Levi
subgroup \(L\) and each rational representative \(a\), the integral over
\(G_{X,sc}(F)\backslash G_{SC}(F)\) of
\(1_{\mathfrak k_{SC}}(\mathrm{Ad}(g^{-1})X_{SC})\,v_{Q_L}(g)\) is computed by
writing \(g = l u k\) with \(l\in L_{sc}(F)\), \(u\in U_{Q_L}(F)\),
\(k\in K_{SC}\). The weight depends only on \(l\), the \(K_{SC}\)-integral is
trivial, and the substitution
\(u \mapsto N = \mathrm{Ad}(u^{-1})Z - Z\), with
\(Z = \mathrm{Ad}(l^{-1}a^{-1})X_{SC}\), replaces \(du\) by
\(|D^{L_{sc}}(X_{SC})|^{1/2}|D^{G_{SC}}(X_{SC})|^{-1/2}\,dN\).
The lattice condition \(Z + N \in \mathfrak k_{SC}\) splits into
\(Z \in \mathfrak k_{SC}\) and \(N \in \mathfrak k_{SC}\), and the
\(N\)-integral is the volume one of \(\mathfrak k_{SC}\cap\mathfrak u_{Q_L}\).
The result is the weighted Lie integral on the Levi.

## Definitions

- `leviCoset f H HM hf g` sends the coset \(H_M m\) of \(H_M\backslash M\) to
  \(H f(m) g\) in \(H\backslash G\). It is well defined because
  \(f(H_M) \le H\).
- `IwasawaQuotientFormula f H HM hf U K ν νM du dk` is the quotient form of the
  Iwasawa integration formula \(dg = dm\,du\,dk\) for \(G = f(M)UK\). For
  every measurable \(\Phi \colon H\backslash G \to [0,\infty]\),
  \(\int_{H\backslash G}\Phi\,d\nu = \int_{H_M\backslash M}\int_U\int_K
  \Phi(H f(m) u k)\,dk\,du\,d\nu_M\). Waldspurger uses this formula on
  \(G_{SC}(F)\) with \(M = L_{sc}(F)\), \(U = U_{Q_L}(F)\) and
  \(K = K_{SC}\), the Haar measures being normalized by the integral model. In
  the order \(l u k\) there is no modulus factor.
- `stabilizer_map_le` proves that an equivariant pair \((f, e)\) carries the
  stabilizer of \(x\) in \(M\) into the stabilizer of \(e(x)\) in \(G\).

## Statement

`LeviDescentStatement` concerns a finite-dimensional Lie algebra
\(\mathfrak g\) over a nonarchimedean local field \(F\) with an action of a
group \(G\). It also has a Lie algebra \(\mathfrak l\) with an action of a
group \(M\), a Lie algebra map \(e\colon\mathfrak l\to\mathfrak g\) and a
homomorphism \(f\colon M\to G\) with \(f(m)e(y) = e(my)\). Let \(x\in\mathfrak l\)
with \(D^G(e(x)) \ne 0\), where \(D\) is `lieDiscriminant`. Assume the following:

1. the quotient Iwasawa formula holds for subgroups \(U, K\) of \(G\), and the
   measure \(dk\) on \(K\) has total mass one;
2. \(K\) preserves the set \(\mathfrak k \subseteq \mathfrak g\);
3. the condition splits: for \(z\in\mathfrak l\) and \(N\) in the submodule
   \(\mathfrak n\), \(e(z)+N\in\mathfrak k\) if and only if
   \(e(z)\in\mathfrak k\) and \(N\in\mathfrak k\);
4. the measure \(dN\) on \(\mathfrak n\) gives \(\mathfrak k\cap\mathfrak n\)
   volume one;
5. for every \(m\in M\) and every measurable \(\varphi\), with
   \(Z = e(m^{-1}x)\),
   \(\int_U \varphi(u^{-1}Z - Z)\,du =
   |D^M(x)|^{1/2}|D^G(e(x))|^{-1/2}\int_{\mathfrak n}\varphi(N)\,dN\);
6. the weight of \(H f(m) u k\) equals the Levi weight of \(H_M m\);
7. the weights and the orbit functions of the unit tests are measurable.

Then
\[
J^G(e(x), 1_{\mathfrak k}) = J^M(x, 1_{e^{-1}(\mathfrak k)}),
\]
where both sides are `weightedLieIntegral`, including the prefactors
\(|D^G(e(x))|^{1/2}\) and \(|D^M(x)|^{1/2}\).

## Jacobian and factor

In hypothesis 5, \(|D^M(x)|^{1/2}|D^G(e(x))|^{-1/2}\) is the factor that
replaces \(du\) by \(dN\). The Jacobian of
\(u\mapsto \mathrm{Ad}(u^{-1})Z - Z\) is its inverse,
\(|\det(\mathrm{ad}\,Z|_{\mathfrak n})|\), measured from the integral-model
measures on \(U\) and \(\mathfrak n\). The identity
\(|\det(\mathrm{ad}\,Z|_{\mathfrak n})|^2 = |D^G(Z)|/|D^M(Z)|\) and the
invariance of both discriminants under conjugation turn the Jacobian into this
factor.

The statement is written so that its ambient data are abstract. In the source,
\(G = G_{SC}(F)\) acts on \(\mathfrak g_{SC}(F)\) by the adjoint action, and
\(M = L_{sc}(F)\), with \(x\) the conjugate \(\mathrm{Ad}(a^{-1})X_{SC}\). Also
\(\mathfrak k = \mathfrak k_{SC}\) and \(\mathfrak n = \mathfrak u_{Q_L}(F)\).
Hypothesis 6 is the restriction of the \(Q_L\)-face weight to \(l u k\).
