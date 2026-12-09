# The non-vanishing of twisted traces at the finite places of Clozel's descent

Clozel's descent (Clozel 1991, §4.4) compares the twisted trace formula of \(\mathrm{GL}_n\)
over a CM field with the stable trace formula of a unitary group. To isolate one
\(\theta\)-stable representation it needs, at the finite places of its finite set \(S\) of places
of the totally real field, local test functions with three properties. The function \(\varphi\) on
\(\mathrm{GL}_n(E)\) is supported in the \(\theta\)-regular set, a function \(f\) on the unitary
group is associated with it, and the twisted trace of \(\varphi\) on the given representation is
not zero (Clozel 1991, printed p. 130, from Lemme 4.10). The module
`Langlands.Shimura.Unitary.HarrisClozelPadicNonvanishing` (namespace
`Langlands.Shimura.ClozelPadicPlace`) states this input,
`HarrisClozelTwistedTraceNonvanishing`, for every quadratic extension \(E/k\) of nonarchimedean
local fields of characteristic zero and every rank \(n\). The file states it and does not prove
it.

## The model

Let \(k\), \(E\) be fields with an algebra structure \(k\to E\), let \(n:\mathbb N\) and let
\(c\) be a \(k\)-algebra automorphism of \(E\).

- `antidiagonal n` is the matrix \(J\in M_n(E)\) with \(J_{ij}=1\) if \(j = n-1-i\) (`j = i.rev`)
  and \(J_{ij}=0\) otherwise. The file proves \(J^2=1\) (`antidiagonal_mul_self`),
  \(J^{\mathsf T}=J\) (`antidiagonal_transpose`) and \(c(J)=J\), with \(c\) applied entrywise
  (`antidiagonal_map`). For \(n=0\) all three are equalities in the zero ring \(M_0(E)\).
- `quasiSplitLinear n c` is the \(k\)-linear map \(X\mapsto J\,c(X)^{\mathsf T}J\) of
  \(M_n(E)\).
- `quasiSplitInvolution n c hc`, for \(c\) with \(c(c(x))=x\) for all \(x\) (`hc`), is the same
  map as an `AlgebraInvolution k (Matrix (Fin n) (Fin n) E)`: a \(k\)-linear anti-automorphism
  of order two. It fixes \(1\) because \(J^2=1\). It reverses products because
  \(J\,c(XY)^{\mathsf T}J = (J\,c(Y)^{\mathsf T}J)(J\,c(X)^{\mathsf T}J)\). It is involutive
  because \(c\circ c=\mathrm{id}\), \(c(J)=J\) and \(J^{\mathsf T}=J\).

For an involution \(\sigma\) of \(M_n(E)\) over \(k\), the Library's notation is as follows
(modules `Langlands.Shimura.Unitary.Involution`, `Langlands.Shimura.Unitary.Similitude`,
`Langlands.Shimura.Unitary.UnitaryTwistedNorm`):

- `σ.inverseUnits` is the automorphism \(\theta(g)=\sigma(g)^{-1}\) of
  \(\mathrm{GL}_n(E)\) = `GeneralLinear n E`.
- `σ.unitary` is the subgroup of \(g\in\mathrm{GL}_n(E)\) with \(g\,\sigma(g)=1\), that is, the
  fixed points of \(\theta\).
- `σ.twistedNorm δ` is the norm \(N\delta=\delta\,\theta(\delta)\).

For \(\sigma\) = `quasiSplitInvolution n c hc` we have \(\theta(g)=J\,(c(g)^{\mathsf T})^{-1}J\),
and \(g\) is unitary exactly when \(c(g)^{\mathsf T}Jg=J\). So `σ.unitary` is the unitary group
\(U(k)\) of the hermitian form with matrix \(J\). When \(E/k\) is a quadratic extension and
\(c\) its nontrivial automorphism, \(U\) is the quasi-split unitary group in \(n\) variables.
Then \(\theta\) is the transpose-inverse twist \(g\mapsto(c(g)^{\mathsf T})^{-1}\) followed by
conjugation by \(J=J^{-1}\): the automorphism of \(\mathrm{GL}_n(E)\) of order two whose fixed
points are \(U(k)\), along which Clozel compares \(U\) with \(\mathrm{GL}_n(E)\). The unitary group has the subspace topology of \(\mathrm{GL}_n(E)\) and the
induced σ-algebra, which is its Borel σ-algebra when \(\mathrm{GL}_n(E)\) has the Borel
σ-algebra.

## Orbit measures

From `Langlands.TraceFormula.TwistedOrbital`, `twistedCentralizer θ δ` is the subgroup
\(\{x \mid x^{-1}\delta\,\theta(x)=\delta\}\), `IsTwistedConjugate ⊤ θ δ δ'` says
\(\delta' = h^{-1}\delta\,\theta(h)\) for some \(h\), and for a measure \(\nu\) on the coset space
\(H\backslash G\) of the \(\theta\)-centralizer \(H\), `twistedOrbitalIntegral θ δ ν φ` is
\(\int_{H\backslash G}\varphi(x^{-1}\delta\,\theta(x))\,d\nu(x)\) (zero if the integrand is not
integrable). `orbitalIntegral` is the case \(\theta=\mathrm{id}\). A measure on \(H\backslash X\) is
compatible with measures on \(X\) and \(H\) (`IsCompatible`, module
`Langlands.Analysis.Local.QuotientMeasure`) when it is nonzero, regular and right-invariant
and Weil's integration formula holds for continuous compactly supported functions.

Let \(\sigma\) be an involution as above, with \(E\) a topological ring and
\(\mathrm{GL}_n(E)\) carrying a Borel σ-algebra.

- `IsConjugateTransport ι ι' a b μ μ'`, for groups \(H\), \(H'\) mapped to
  \(\mathrm{GL}_n(E)\) by \(\iota\), \(\iota'\) and measures \(\mu\) on \(H\), \(\mu'\) on
  \(H'\): some \(x\in\mathrm{GL}_n(E)\) satisfies \(x^{-1}ax=b\), and the image of \(\mu\) under
  \(h\mapsto x^{-1}\iota(h)x\) equals the image of \(\mu'\) under \(\iota'\).
- `unitaryCentralizer σ γ` is the centralizer \(U_\gamma\) of \(\gamma\in U\) in \(U\), and
  `thetaCentralizer σ δ` is the \(\theta\)-centralizer \(G^\theta_\delta\) of
  \(\delta\in\mathrm{GL}_n(E)\).
- `OrbitMeasures σ μ H ι a γ μγ`, for a topological group \(X\) with Borel σ-algebra, a measure
  \(\mu\) on \(X\), a subgroup \(H\) of \(X\), a map \(\iota:X\to\mathrm{GL}_n(E)\), a point \(a\)
  and a measure \(\mu_\gamma\) on \(U_\gamma\), consists of a right-invariant Haar measure
  `centralizer` on \(H\) and a measure `quotient` on \(H\backslash X\). The field `transport`
  requires that the centralizer measure match \(\mu_\gamma\) by `IsConjugateTransport` from
  \(a\) to \(\gamma\), and the field `compatible` requires the quotient measure to be compatible
  with \(\mu\) and the centralizer measure.
- `UnitaryStableClass σ μU γ μγ` is a finite list of representatives \(\gamma_1,\dots,\gamma_m\)
  of the \(U\)-conjugacy classes of the elements of \(U\) that are conjugate to \(\gamma\) in
  \(\mathrm{GL}_n(E)\). Each representative is conjugate to \(\gamma\) in \(\mathrm{GL}_n(E)\),
  no two are conjugate in \(U\), and every element of \(U\) conjugate to \(\gamma\) in
  \(\mathrm{GL}_n(E)\) is \(U\)-conjugate to one of them. Each representative carries
  `OrbitMeasures` for \(X=U\), \(H=U_{\gamma_i}\), \(\iota\) the inclusion and \(a=\gamma_i\).
  Its `stableOrbitalIntegral f` is
  \(SO_\gamma(f)=\sum_i O_{\gamma_i}(f)\), each orbital integral taken with the quotient measure
  of the representative.
- `TwistedStableClass σ μG γ μγ` is a finite list of representatives \(\delta_1,\dots,\delta_m\)
  of the \(\theta\)-conjugacy classes of the \(\delta\in\mathrm{GL}_n(E)\) whose norm
  \(N\delta\) is conjugate to \(\gamma\) in \(\mathrm{GL}_n(E)\), with the same three conditions
  for \(\theta\)-conjugacy. Each representative carries `OrbitMeasures` for
  \(X=\mathrm{GL}_n(E)\), \(H=G^\theta_{\delta_i}\), \(\iota=\mathrm{id}\) and \(a=N\delta_i\).
  Its `stableOrbitalIntegral φ` is \(SO_{\delta\theta}(\varphi)=\sum_i O_{\delta_i\theta}(\varphi)\),
  the sum of `twistedOrbitalIntegral σ.inverseUnits δᵢ` with the quotient measures.
- `IsAssociated σ μG μU φ f` (Clozel 1991, (4.15)(i), printed p. 125), for measures \(\mu_G\) on
  \(\mathrm{GL}_n(E)\) and \(\mu_U\) on \(U\), says the following. Let \(\gamma\in U\) be
  regular semisimple in \(\mathrm{GL}_n(E)\) (`IsRegularSemisimple`: its characteristic
  polynomial is separable). Let \(\mu_\gamma\) be any right-invariant Haar measure on
  \(U_\gamma\), and take any `UnitaryStableClass` for \(\gamma\) and \(\mu_\gamma\). Then
  \(SO_\gamma(f)=0\) if no norm \(N\delta\) is conjugate to \(\gamma\) in \(\mathrm{GL}_n(E)\).
  If some norm is, then \(SO_\gamma(f)=SO_{\delta\theta}(\varphi)\) for every
  `TwistedStableClass` for \(\gamma\) and \(\mu_\gamma\).
- `IsThetaRegularSupported σ φ`: \(\varphi(\delta)\neq0\) implies that \(N\delta\) is regular
  semisimple.

### Why the conjugation transport is the right normalization

Clozel compares orbital integrals for measures on the centralizers that correspond to each
other (Clozel 1991, §4.2–4.4). For regular semisimple elements the centralizers are tori, and
the file realizes the correspondence by conjugation inside \(\mathrm{GL}_n(E)\). The following
facts show that this is possible and does not depend on choices. They explain the definitions
and are not proved in the file.

- **Unitary side.** Let \(\gamma,\gamma'\in U\) be regular semisimple with
  \(x^{-1}\gamma'x=\gamma\) for some \(x\in\mathrm{GL}_n(E)\). The centralizer of \(\gamma\) in
  \(\mathrm{GL}_n(E)\) is \(E[\gamma]^\times\), which is commutative. Conjugation by \(x\) maps
  \(p(\gamma')\) to \(p(\gamma)\), and \(\sigma\) acts on \(E[\gamma]\) by
  \(p(\gamma)\mapsto p^{c}(\gamma^{-1})\), and likewise on \(E[\gamma']\). So conjugation
  commutes with \(\sigma\) and maps \(U_{\gamma'}\) onto \(U_\gamma\). Two such \(x\) differ by
  an element of \(E[\gamma]^\times\), which acts trivially on \(U_\gamma\) by conjugation. The
  transported measure therefore depends only on \(\gamma'\) and \(\mu_\gamma\).
- **Twisted side.** Let \(\delta\in\mathrm{GL}_n(E)\) with \(N\delta\) regular semisimple and
  \(x^{-1}(N\delta)x=\gamma\in U\). If \(g\in G^\theta_\delta\), then \(\delta\,\theta(g)=g\delta\),
  so \(g\) commutes with \(N\delta\). Since \(\theta(\gamma)=\gamma\) and
  \(\theta(N\delta)=\delta^{-1}(N\delta)\delta\), the element \(y=\delta\,\theta(x)x^{-1}\) also
  commutes with \(N\delta\). Both lie in the commutative algebra \(E[N\delta]\), so they commute.
  A short computation then shows that \(x^{-1}gx\) is fixed by \(\theta\). The same computation
  run backwards gives \(x^{-1}G^\theta_\delta x=U_\gamma\). This is the standard identification of
  the twisted centralizer with the centralizer of the norm, which for tori is an isomorphism over
  \(k\).
- A quotient measure compatible with a given pair of Haar measures is unique. So the stable
  orbital integrals do not depend on the chosen representatives or orbit measures, and
  quantifying over all of them in `IsAssociated` asks no more than Clozel's (4.15)(i).

With \(\theta\)-regular \(\delta\), the \(\theta\)-classes whose norms are conjugate to \(\gamma\)
form the stable \(\theta\)-class of \(\delta\). This is because the norm is injective on stable
classes. Elements of \(U\) conjugate to \(\gamma\) in \(\mathrm{GL}_n(E)\) are exactly the
elements stably conjugate to \(\gamma\), because regular semisimple elements of
\(\mathrm{GL}_n(E)\) that are conjugate over an algebraic closure are conjugate over \(E\).

## The statement

`HarrisClozelTwistedTraceNonvanishing` asserts the following. Let \(k\) be a nonarchimedean
local field of characteristic zero and \(E\) a nonarchimedean local field that is a
\(k\)-algebra of dimension \(2\), with the topology of \(E\) the module topology over \(k\). Let
\(c\) be a \(k\)-algebra automorphism of \(E\) with \(c\circ c=\mathrm{id}\) and
\(c\neq\mathrm{id}\), and let \(n:\mathbb N\). Put \(\sigma\) = `quasiSplitInvolution n c hc` and
give \(\mathrm{GL}_n(E)\) its topology as the units of \(M_n(E)\) and its Borel σ-algebra. Let
\(\rho\) be an irreducible admissible representation of \(\mathrm{GL}_n(E)\) on a complex vector
space \(V\). Let \(I\) be an isomorphism from \(\rho\) to \(\rho\circ\theta\), that is,
\(I\rho(g)=\rho(\theta(g))I\). Let \(\mu_G\) and \(\mu_U\) be Haar measures on
\(\mathrm{GL}_n(E)\) and on \(U\). Then there are Schwartz–Bruhat functions (locally constant
with compact support) \(\varphi\) on \(\mathrm{GL}_n(E)\) and \(f\) on \(U\) such that

1. `IsThetaRegularSupported σ φ`;
2. `IsAssociated σ μG μU φ f`;
3. \(\operatorname{tr}(\rho(\varphi)\circ I)\neq0\), where \(\rho(\varphi)=\int\varphi(g)\rho(g)\,d\mu_G(g)\)
   (`Langlands.BaseChange.twistedDistribution μG ρ hρ I.toLinearMap φ`, the trace of a
   finite-rank operator).

## Origin and justification

Clozel 1991, printed p. 130, in the proof of Proposition 4.11, chooses \(\varphi_w\) at each finite
place \(w\) of \(S\) with regular support, associated with some \(f_w\), and with nonzero twisted
trace on the local component of the \(\theta\)-stable representation. He justifies the choice
by Lemme 4.10 (printed p. 128) and by the fact that "le caractère tordu ... est une fonction non
nulle sur l'ensemble régulier". The statement here is that choice, for every irreducible
admissible \(\theta\)-stable \(\rho\). The argument runs as follows.

- **The twisted trace is not zero.** Take an open compact \(\theta\)-stable subgroup \(K\) with
  \(V^K\neq0\). Then \(I\) preserves the finite-dimensional space \(V^K\), and the Hecke algebra
  of \(K\) acts on it irreducibly. By Jacobson density some \(\varphi\) bi-invariant under \(K\)
  has \(\rho(\varphi)\) equal to \((I|_{V^K})^{-1}\) on \(V^K\) and zero on a complement, so
  \(\operatorname{tr}(\rho(\varphi)I)=\dim V^K\neq0\).
- **Regular support.** The twisted distribution is given by a locally integrable function that
  is locally constant on the open dense \(\theta\)-regular set (the twisted analogue of
  Harish-Chandra's theorem, proved by Clozel for twisted characters of \(p\)-adic groups). It is
  therefore nonzero at some \(\theta\)-regular \(\delta_0\). The characteristic function of a
  small neighbourhood of \(\delta_0\) on which it is constant has regular support and nonzero
  twisted trace.
- **An associated \(f\).** Lemme 4.10 provides \(f\) associated with any \(\varphi\) supported
  in a small enough neighbourhood of a \(\theta\)-regular \(\delta\) whose norm comes from \(U\),
  that is, is stably conjugate to an element of \(U(k)\). Here \(U\) is quasi-split with simply
  connected derived group, so every stable class defined over \(k\) meets \(U(k)\) (Kottwitz,
  *Rational conjugacy classes in reductive groups*, 1982), and every norm comes from \(U\).

Clozel's (4.15)(ii) is omitted. It requires the twisted orbital integrals of \(\varphi\) to
vanish at \(\theta\)-regular \(\delta\) whose norm does not come from \(U\). Here \(U\) is
quasi-split, so, as explained above, every regular twisted norm comes from \(U\) and (ii) is
vacuous. Clozel adds (ii) because his global unitary group is not quasi-split everywhere, and
he remarks (printed p. 125) that in his setting it concerns only the archimedean places: the
only finite places where his group is not quasi-split are places of the base field that split
in the CM extension, and at such a place the norm of a twisted element is represented in the
unitary group by the product of its two components, so every norm comes from the unitary group
and (ii) holds automatically there.

The model uses the hermitian form with matrix \(J\) and the twist \(X\mapsto J\,c(X)^{\mathsf T}J\).
Any other quasi-split hermitian form over \(E/k\) is similar to it: after an \(E\)-linear change
of basis it becomes a multiple \(aJ\) with \(a \in k^\times\). Isometry can fail; for \(E/k\)
unramified, \(\pi\) a uniformizer of \(k\) and \(n = 3\), the forms \(J\) and \(\pi J\) both
have Witt index one, but an isometry would make the determinant ratio \(\pi^3\) a norm from
\(E\), and norms from \(E\) have even valuation. Similarity suffices: multiplying the form by
\(a \in k^\times\) does not change its adjoint involution, and the change of basis conjugates
one involution into the other, transporting the matrix model. Moving the statement along such
a transport is left to its users.

## References

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), 97–145: §4.2–4.4, (4.15)(i)(ii) (printed
  p. 125), Lemme 4.10 (printed p. 128), proof of Proposition 4.11 (printed pp. 129–130).
- R. Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982),
  785–806.
