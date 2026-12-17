# 5.6.2 and 5.6.5 as consequences of Lemmas 5.6.1 and 5.6.3

B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), 5.6.2 and 5.6.5 (printed pp. 100–101); source
`ngo-2010-fundamental-lemma-published`. Ngô obtains the function
\(\delta:\Psi\to\mathbb N\) from Lemme 5.6.1 and deduces its decrease from
the "well-known statement on smooth commutative group schemes", which he
states as Lemme 5.6.3:

> 5.6.2. — On en déduit une application \(\delta:\Psi\to\mathbb N\) dans
> \(\mathbb N\) tel que pour tout \(\tilde a=(a,\tilde\infty)\in
> \tilde{\mathcal A}_\psi(\bar k)\), on a \(\delta_a=\delta(\psi)\). Cette
> fonction est décroissante c'est-à-dire si \(\psi\geq\psi'\), on a
> \(\delta(\psi)\leq\delta(\psi')\). Il s'agit d'un cas particulier de
> l'énoncé bien connu sur les schémas en groupes lisses commutatifs.

> 5.6.5. — Il résulte de 5.6.2 que pour tout entier \(\delta\in\mathbb N\), la
> réunion des strates \(\tilde{\mathcal A}_\psi\) avec \(\psi\in\Psi\) tel que
> \(\delta(\psi)\geq\delta\) est un fermé de \(\tilde{\mathcal A}\).

## Statement

`DeltaAntitoneOnStrataReduction` (universes `u v w z`) is the implication

```
ChevalleyRankSemicontinuityStatement.{u} →
  DeltaConstantOnStrataStatement.{u, v, w, z} →
    DeltaAntitoneOnStrataStatement.{u, v, w, z}
```

between three statements of the Library:

- `Langlands.AbelianScheme.ChevalleyRankSemicontinuityStatement`
  (Ngô, Lemme 5.6.3) for schemes in universe `u`: every geometric fibre of a
  smooth commutative group scheme has an abelian rank and an affine rank in the
  sense of `HasChevalleyRanks`, these depend only on the image point, and for
  every \(n\) the loci (`chevalleyRankLocus`) where the abelian rank is at
  least \(n\) and where the affine rank is at most \(n\) are open;
- `Langlands.Ngo.Hitchin.DeltaConstantOnStrataStatement` (Ngô, Lemme 5.6.1):
  in its setting (field \(k\) in universe `u`, finite groups \(W\), \(D\) in
  universes `v`, `w`, lattice \(L\) in universe `z`), the invariant
  `cameralDelta` is unchanged under extension of algebraically closed fields
  (`DeltaExtensionInvariant`), and its value at the forgetful image of a point
  of the pointed base depends only on the stratum of the point, for every
  radicial stratification of the projection of the pointed space of
  simultaneous normalizations;
- `Langlands.Ngo.Hitchin.DeltaAntitoneOnStrataStatement` (Ngô, 5.6.2 and
  5.6.5): in the same setting and universes, for a smooth commutative group
  scheme \(E\) over the pointed base whose abelian rank at every geometric
  point is \(n-\delta\), the sets \(\{\delta\ge m\}\) are closed, the sets
  \(\{\delta=m\}\) are locally closed, and \(\delta\) is the composite of the
  stratum label with an antitone function of the strata.

The universes are those in which the three statements are applied to one
another: 5.6.3 is used for group schemes over the pointed base, a scheme in
universe `u`, and 5.6.1 with the same data as 5.6.2.

## Comparison with the source

Ngô's deduction applies Lemme 5.6.3 to the stack of \(J_a\)-torsors
trivialized at \(\infty\); the statement `DeltaAntitoneOnStrataStatement`
takes instead any smooth commutative group scheme \(E\) whose abelian rank is
complementary to \(\delta\), as its page
`Langlands/Ngo/Hitchin/DeltaSemicontinuity.md` explains. This file records
only that 5.6.2 and 5.6.5, in that form, follow from 5.6.3 and 5.6.1, as Ngô
says; it states the implication and does not prove it.
