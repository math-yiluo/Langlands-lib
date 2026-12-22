# The mass of the Levi part of a position compact over two fields

This module concerns the constant
\(\operatorname{mes}(L(F)\cap nKn^{-1})\) that divides each cell term of the
cell expansion `CellExpansionStatement` (module `FacetCellExpansion`). In
Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.9, proof of
Proposition 6.9, formula (14), it is the factor
\(\operatorname{mes}(R'_{d'}\cap\operatorname{Ad}(n'_F)G'_{d',v'})\) of the
constant \(c(n')\). The comparison of the two fields in the proof uses that
this factor depends only on the data over the common residue field, as in
Lemma 5.4. The module proves the reduction of the moved mass to the mass at
the identity and states the comparison as the proposition
`LeviMassStatement`, which it does not prove.

## Notation

As in `FacetInheritedParabolic` and `FacetCellExpansion`:
`Y : Inherited t S W v₀ e P` is the inherited datum over a local field \(F\)
with ambient group `Y.C.G`; `J : Y.Parabolic T q` is a rational parabolic
\(Q=LN\) with Levi map `J.l : L ⟶ Y.C.G`, whose Levi \(L\) is a chart with
roots \(T\) restricted from `Y.C` and has the integral model `J.model` with
integral points \(L(F)\cap K_{v_0}\) (field `J.compact`). A position
`U : Y.At Z` at a residual `Z : Residual t v` has the compact
\(K=\) `U.compact.K`, the fixer of \(v\) in \(G(F)\) (field `U.full`).
`J.leviMass U n` is the mass of \(\{l\in L(F) : n^{-1}ln\in K\}\) for the
Haar measure `RationalLie.groupHaar J.model`.

## Contents

- `Inherited.Parabolic.leviMass_moves`: if `hn : U.Moves U' n φ ψ`, that is
  \(n\) is integral and \(g\in K_{U'}\iff n^{-1}gn\in K_U\), then
  `J.leviMass U n = J.leviMass U' 1`. The two sets of the definition coincide
  by `hn.group`.

- `LeviMassStatement`: let \(k\) be a finite field and \(F\), \(F'\) local
  fields with residue field \(k\), with inherited data `Y`, `Y'` of the same
  transport `t`, words `W`, base point `v₀` and identification `e`. Assume
  `WaldspurgerGood N (ringChar k)`, `Module.finrank ℤ D.X ≤ N`,
  `t.Invariant e`, `t.Position v₀` and `t.Position v`. Then for positions
  `U : Y.At Z`, `U' : Y'.At Z` at the same residual `Z` and rational
  parabolics `J : Y.Parabolic T q`, `J' : Y'.Parabolic T q` with the same
  roots,
  \[
  \texttt{J.leviMass U 1}=\texttt{J'.leviMass U' 1},
  \]
  that is
  \(\operatorname{mes}(L(F)\cap K_v)=\operatorname{mes}(L'(F')\cap K'_v)\)
  for the Haar measures normalized by \(L(F)\cap K_{v_0}\) and
  \(L'(F')\cap K'_{v_0}\).

## Relation to the source

With `leviMass_moves`, the coefficient
\(\operatorname{mes}(L(F)\cap n_jKn_j^{-1})^{-1}\) of a cell of
`CellExpansionStatement` at the representative \(n_j\) of a moving cell
(`FacetDoubleCosets`) is the mass at the identity for the moved position.
`LeviMassStatement` then makes the coefficients of matching cells over \(F\)
and \(F'\) equal. Waldspurger takes this equality as part of the assertion
that \(c(n')\) depends only on the residual data. The statement fixes the
masses by the integral models of the Levi subgroups, and the unipotent mass
does not appear, because `Inherited.Parabolic.integral` already divides by
it.

## Proof route

The intended proof compares \(L(F)\cap K_v\) and \(L(F)\cap K_{v_0}\) with
an Iwahori subgroup of \(L(F)\) contained in both. Each index is a number of
points over \(k\) computed from the reductive quotient at \(v\) or \(v_0\).
These quotients depend only on the restricted root datum with roots \(T\),
the transport `t` and the positions of \(v\) and \(v_0\), so the two indices
and hence the two masses agree over \(F\) and \(F'\).
