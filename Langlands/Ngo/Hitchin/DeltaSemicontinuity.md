# Semicontinuity of δ and the strata of constant δ

B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), 5.6.2 and 5.6.5 (printed pp. 100–101); source
`ngo-2010-fundamental-lemma-published`:

> 5.6.2. — On en déduit une application \(\delta:\Psi\to\mathbb N\) dans
> \(\mathbb N\) tel que pour tout \(\tilde a=(a,\tilde\infty)\in
> \tilde{\mathcal A}_\psi(\bar k)\), on a \(\delta_a=\delta(\psi)\). Cette
> fonction est décroissante c'est-à-dire si \(\psi\geq\psi'\), on a
> \(\delta(\psi)\leq\delta(\psi')\). Il s'agit d'un cas particulier de
> l'énoncé bien connu sur les schémas en groupes lisses commutatifs. On ne peut
> pas l'appliquer directement à \(\mathcal P\) qui n'est pas un schéma en
> groupes mais un champ de Picard. Néanmoins, il s'applique si on considère le
> champ des \(J_a\)-torseurs munis d'une trivialisation au point \(\infty\).

> 5.6.5. — Il résulte de 5.6.2 que pour tout entier \(\delta\in\mathbb N\), la
> réunion des strates \(\tilde{\mathcal A}_\psi\) avec \(\psi\in\Psi\) tel que
> \(\delta(\psi)\geq\delta\) est un fermé de \(\tilde{\mathcal A}\). Il s'ensuit
> que \(\tilde{\mathcal A}_\delta=\bigsqcup_{\delta(\psi)=\delta}
> \tilde{\mathcal A}_\psi\) est un ouvert dans le sous-schéma fermé ci-dessus
> mentionné. C'est donc un sous-schéma localement fermé de
> \(\tilde{\mathcal A}\).

The "well-known statement on smooth commutative group schemes" is Lemma 5.6.3,
which the Library states as
`Langlands.AbelianScheme.ChevalleyRankSemicontinuityStatement`: the abelian
rank of the geometric fibres of a smooth commutative group scheme is lower
semicontinuous.

This file states 5.6.2 and 5.6.5 and does not prove them.

## Statement

`DeltaAntitoneOnStrataStatement` quantifies over the same data, with the same
hypotheses, as `Langlands.Ngo.Hitchin.DeltaConstantOnStrataStatement` (Ngô's
Lemma 5.6.1): a field \(k\), a smooth geometrically connected projective curve
\(X\) over \(k\), a parameter scheme \(A\) locally of finite type and
quasi-compact over \(k\), the finite flat cover \(\pi:T\to C\) with its finite
étale group scheme `Wₛ` and invariant action \(\rho\), a parameter `a` and a
mark `x : A ⟶ X`, finite groups \(W\), \(D\) with \(\varphi\), the cover
\(P\) with deck sections `F`, and the lattice \(L\) with the action
\(\kappa\) of \(W\rtimes_\varphi D\); \(|W|\cdot|D|\) is assumed nonzero in
\(k\). With \(U\) = `regularBase X rs a` and \(\Delta\) =
`cameralDelta X rs a ρ π hπ P F κ`, write
\(\delta(y)\) = `deltaAtPoint U.left Δ (forgetToRegular X rs a π x y)` for a
point \(y\) of the pointed base `pointedBase X rs a π x`; this is Ngô's
\(\tilde a=(a,\tilde\infty)\mapsto\delta_a\).

The statement then takes a commutative group scheme \(E\) over the pointed base
with smooth structure morphism and a natural number \(n\), and assumes that at
every geometric point \(s:\operatorname{Spec}\Omega\to\tilde{\mathcal A}\)
(\(\Omega\) algebraically closed), whenever the fibre of \(E\) at \(s\) has
abelian rank \(r\) and affine rank \(t\) in the sense of
`Langlands.AbelianScheme.HasChevalleyRanks`, one has
\(r+\Delta_\Omega(s\circ\texttt{forgetToRegular})=n\). It concludes:

1. (5.6.5) For every \(m\in\mathbb N\), the set of points \(y\) of the pointed
   base with \(m\le\delta(y)\) is closed, and the set with \(\delta(y)=m\) is
   locally closed.
2. (5.6.2) For every scheme \(N\) with a morphism \(p:N\to U\) carrying a
   universal cameral normalization
   `M : CameralNormalization X (regularParameter X rs a) ρ π hπ p`
   (`M.IsUniversal`) and every `RadicialStratification` \(S\) of the
   projection `(pointedNormalization X rs a π x p).hom` to the pointed base,
   there is a function \(\delta_S\) from the strata of \(S\) to \(\mathbb N\)
   which is antitone and satisfies \(\delta(y)=\delta_S(\text{label of }y)\)
   for every point \(y\).

The order on the strata is that of `Langlands.Topology.FrontierStratification`:
\(i\le j\) when the closure of the stratum \(j\) is the union of the strata
below it, so that \(i\le j\) means that the stratum \(i\) lies in the closure of
the stratum \(j\). This is Ngô's order on \(\Psi\), whose maximal element
\(\psi_G\) is the open stratum, so "antitone" is Ngô's "décroissante": the
value of \(\delta\) can only jump up on smaller strata.

## Comparison with the source

- Ngô deduces the decrease from Lemma 5.6.3 applied to the stack of
  \(J_a\)-torsors with a trivialization at \(\infty\), which over the pointed
  base is a smooth commutative group scheme. Here that group scheme is not
  constructed; the statement holds for any smooth commutative group scheme
  \(E\) over the pointed base whose abelian rank is \(n-\delta\) at every
  geometric point. This is the property of the rigidified Picard group that
  Ngô's argument uses: by Ngô 4.9.3 (recalled in 5.6.6), the affine part of
  the identity component of \(\mathcal P_a\) has dimension \(\delta_a\), and
  \(\mathcal P\) is smooth over the base with \(\dim\mathcal P_a\)
  independent of \(a\), so the abelian rank is
  \(\dim\mathcal P_a-\delta_a\); the trivialization at \(\infty\) adds the
  affine group of automorphisms of the torsor at \(\infty\) and changes only
  the affine rank. The comparison of \(\delta\) with the Picard group is not
  part of this statement.
- Ngô states 5.6.5 for the union of the strata with \(\delta(\psi)\geq\delta\).
  Conclusion 1 is stated directly for the level sets of \(\delta\) on the
  pointed base, without reference to a stratification; together with
  conclusion 2 it gives Ngô's formulation, since a union of strata is the set
  of points whose label lies in it.
- As in `Langlands.Ngo.Hitchin.DeltaConstantOnStrataStatement`, conclusion 2
  is made for every radicial stratification of the projection, not only for
  the one constructed in (5.3.3), and for arbitrary data \(L,\kappa\). The
  strata of a `RadicialStratification` are nonempty (they are irreducible), so
  the function \(\delta_S\) is determined by \(\delta\).
- The data and hypotheses taken over from 5.6.1 are those needed to make
  \(\delta\) and the strata meaningful; the assumption that \(|W|\cdot|D|\) is
  invertible in \(k\) is explained in
  `Langlands/Ngo/Hitchin/DeltaConstancy.md`.
