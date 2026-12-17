# δ on the normalization strata when the outer group acts freely

B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), Lemme 5.6.1, 5.6.2 and 5.6.5 (printed pp. 100–101); source
`ngo-2010-fundamental-lemma-published`:

> 5.6.1. — La fonction \(\tilde a\mapsto\delta(a)\) est constante sur chaque
> strate \(\tilde{\mathcal A}_\psi\) pour tout \(\psi\in\Psi\).

> 5.6.2. — On en déduit une application \(\delta:\Psi\to\mathbb N\) dans
> \(\mathbb N\) tel que pour tout \(\tilde a=(a,\tilde\infty)\in
> \tilde{\mathcal A}_\psi(\bar k)\), on a \(\delta_a=\delta(\psi)\). Cette
> fonction est décroissante c'est-à-dire si \(\psi\geq\psi'\), on a
> \(\delta(\psi)\leq\delta(\psi')\).

> 5.6.5. — Il résulte de 5.6.2 que pour tout entier \(\delta\in\mathbb N\), la
> réunion des strates \(\tilde{\mathcal A}_\psi\) avec \(\psi\in\Psi\) tel que
> \(\delta(\psi)\geq\delta\) est un fermé de \(\tilde{\mathcal A}\). [...]
> C'est donc un sous-schéma localement fermé de \(\tilde{\mathcal A}\).

The Library already states these results as
`Langlands.Ngo.Hitchin.DeltaConstantOnStrataStatement` (5.6.1) and
`Langlands.Ngo.Hitchin.DeltaAntitoneOnStrataStatement` (5.6.2 and 5.6.5).
Those statements assume that \(|W|\cdot|D|\) is invertible in the ground field
and allow any action of the finite group \(D\) on the cover \(P\). This file
states the same results under different hypotheses: only \(|W|\) is assumed
invertible, and \(D\) acts freely on the geometric points of \(P\). This covers
Ngô's setting with a splitting Galois cover whose group may have order
divisible by the characteristic. Neither version implies the other.

This file states the results and does not prove them.

## Statements

Both statements quantify over the data of
`Langlands.Ngo.Hitchin.DeltaConstantOnStrataStatement`: a field \(k\), a
smooth geometrically connected projective curve \(X\) over \(k\), a parameter
scheme \(A\) locally of finite type and quasi-compact over \(k\), a finite flat
surjective \(\pi:T\to C\) étale over the open `rs`, a finite étale group scheme
`Wₛ` acting on \(T\) with \(\pi\) invariant, a parameter `a : Parameter X C A`,
a mark `x : A ⟶ X`, finite groups \(W\) and \(D\) with an action \(\varphi\) of
\(D\) on \(W\), a finite étale cover \(P\) of the curve with deck sections
`F : DeckSections P Wₛ φ`, and a finitely generated free \(\mathbb Z\)-module
\(L\) with an action \(\kappa\) of \(W\rtimes_\varphi D\). In place of the
hypothesis \(|W|\cdot|D|\neq0\) in \(k\), they assume:

- \(|W|\) is nonzero in \(k\);
- for every algebraically closed field \(\Omega\), every geometric point
  \(q:\operatorname{Spec}\Omega\to P\) and every \(d\in D\), if
  \(q\) followed by the deck automorphism `F.deck d` equals \(q\), then
  \(d=1\). In words, \(D\) acts freely on the geometric points of \(P\).

With \(U\) = `regularBase X rs a`, \(\Delta\) =
`cameralDelta X rs a ρ π hπ P F κ`, and
\(\delta(y)\) = `deltaAtPoint U.left Δ (forgetToRegular X rs a π x y)` for a
point \(y\) of the pointed base `pointedBase X rs a π x` (Ngô's
\(\tilde a=(a,\tilde\infty)\mapsto\delta_a\)):

`DeltaConstantOnStrataFreeDeckStatement` (5.6.1) asserts
1. `DeltaExtensionInvariant U.left Δ`: the value of \(\Delta\) at a geometric
   point does not change under an extension of algebraically closed fields;
2. for every scheme \(N\) with a morphism \(p:N\to U\) carrying a universal
   cameral normalization
   `M : CameralNormalization X (regularParameter X rs a) ρ π hπ p`
   (`M.IsUniversal`), every `RadicialStratification` \(S\) of the projection
   `(pointedNormalization X rs a π x p).hom` to the pointed base, and every
   stratum \(i\), there is \(d\) with \(\delta(y)=d\) for every point \(y\) of
   the pointed base with label \(i\).

`DeltaAntitoneOnStrataFreeDeckStatement` (5.6.2 and 5.6.5) takes in addition
a commutative group scheme \(E\) over the pointed base with smooth structure
morphism and \(n\in\mathbb N\) such that at every geometric point
\(s:\operatorname{Spec}\Omega\to\tilde{\mathcal A}\), whenever the fibre of
\(E\) at \(s\) has abelian rank \(r\) and affine rank \(t\) in the sense of
`Langlands.AbelianScheme.HasChevalleyRanks`, one has
\(r+\Delta_\Omega(s\circ\texttt{forgetToRegular})=n\). It concludes:
1. (5.6.5) for every \(m\in\mathbb N\), the set of points \(y\) with
   \(m\le\delta(y)\) is closed and the set with \(\delta(y)=m\) is locally
   closed;
2. (5.6.2) for every universal cameral normalization \(M\) over \(p:N\to U\)
   and every radicial stratification \(S\) as above, there is an antitone
   function \(\delta_S\) from the strata of \(S\) to \(\mathbb N\) with
   \(\delta(y)=\delta_S(\text{label of }y)\) for every point \(y\).

The order on strata is that of `Langlands.Topology.FrontierStratification`
(\(i\le j\) when the stratum \(i\) lies in the closure of the stratum \(j\)),
which is Ngô's order on \(\Psi\); "antitone" is Ngô's "décroissante".

## Comparison with the source

- Ngô assumes throughout that the characteristic is \(0\) or greater than
  \(2h\), so in particular that it does not divide \(|W|\) (printed p. 8). He
  works with the quasi-split form of \(W\) over \(X\). To split it he uses a
  finite étale Galois cover \(X_\rho\to X\) with group \(\Theta_\rho\) that
  trivializes the outer torsor \(\rho_G\), together with the diagonal action of
  \(W\rtimes\Theta_\rho\) (Lemme 2.4.4, printed p. 35). Nothing restricts the
  order of \(\Theta_\rho\): when the centre of \(G\) contains a torus, or when
  the derived group has many isomorphic simple factors, the outer group can
  have order divisible by the characteristic. The deck group of a Galois cover
  acts freely on its geometric points. The freeness hypothesis here is that
  property of \(P\), which is what replaces the invertibility of \(|D|\).
- Why only \(|W|\) needs to be invertible: on the split cameral curve over a
  geometric point, \(D\) moves the coordinate in \(P\) by its deck action and
  \(W\) preserves it. So \(D\) permutes freely the points of \(P\) under the
  support of \(\xi_*\mathcal O/\mathcal O\). The \(W\)-invariants of
  \(\mathfrak t\otimes H^0(\xi_*\mathcal O/\mathcal O)\) therefore form an
  induced representation of \(D\), and taking \(D\)-invariants divides their
  dimension by \(|D|\). This is a remark on the mathematics, not part of the
  statement.
- The replacement of the \(J_a\)-torsors trivialized at \(\infty\) by an
  assumed group scheme \(E\), the formulation of 5.6.5 for level sets, the use
  of every radicial stratification and of arbitrary \(L,\kappa\) are as in
  `Langlands/Ngo/Hitchin/DeltaSemicontinuity.md` and
  `Langlands/Ngo/Hitchin/DeltaConstancy.md`.
