# Induced centres after unramified base change

`Langlands.BaseChange.Unitary.PrincipalSeries.unramifiedBaseChangeInducedCenter`
proves `UnramifiedBaseChangeInducedCenter M` for every rational Borel model
`M` in the statement.

Let \(Z\to G\) be the supplied scheme-theoretic centre, and choose a finite
Galois field \(F/k\) splitting the induced torus \(Z\). Mathlib supplies a
separable polynomial \(p\) over \(k\) with splitting field \(F\).
The splitting field \(K\) of the image of \(p\) in \(E[X]\) is finite Galois
over \(E\). Since \(p\) also splits over \(K\), the splitting-field lifting
property gives a \(k\)-embedding \(F\to K\). These maps give both scalar
towers required by `IsInducedTorus.baseChange_of_common_splitting`.
That theorem transports the character basis to \(K\), where the action of
an \(E\)-automorphism restricts to the action of a \(k\)-automorphism of
\(F\). It follows that \(Z_E\) is induced.

The centre representative pulls back to \(Z_E\to G_E\) by
`IsSchemeTheoreticCenter.baseChange`. Postcomposing with the supplied
ambient isomorphism \(G_E\cong M_E.\mathrm{group}\) gives the full
scheme-theoretic centre of the model by `IsSchemeTheoreticCenter.comp_iso`.
The proof uses the field-group isomorphism and applies to arbitrary field
extensions in the common universe.

## Sources

- Borel, *Linear Algebraic Groups*, second enlarged edition (1991), §8.5,
  printed p. 114, identifies a free basis of the characters of a split
  diagonalizable group with its split-torus coordinates.
  `borel-1991-linear-algebraic-groups-second`,
  SHA-256 `7c62e6b8fdb26c0490a3cce4afbd8c9d0c02fb90a1f03e21699bd21ecdfca16e`.
- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Definition
  2.5.1, printed p. 86, gives the permuted-basis criterion for induced tori.
  `kaletha-prasad-2023-bruhat-tits-new-approach`,
  SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
- Conrad–Gabber–Prasad, *Pseudo-reductive Groups*, second edition (2015),
  A.1.9–A.1.10, printed pp. 468–469, give the scheme-theoretic centre
  and its compatibility with field extension.
  `conrad-gabber-prasad-2015-pseudo-reductive`,
  SHA-256 `1b77af44c90211db9a3efa50896a3722f4fd2df332b7ce2ec52202eb243e7f54`.
