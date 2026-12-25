# Regular tests for induced occurrences: the proof

`Langlands.Endoscopy.Tempered.inducedGerm` proves
[`InducedGermStatement`](InducedGermStatement.md). This statement is a
criterion for the regular tests in the scalar argument of H. Atobe,
W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez and S. W. Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3 (AGIKMS): the regular coefficient calculation of
Appendix D.4, pp. 188–189, with the normalizations of D.3 and D.5. The
proof combines four theorems of the Library and one lemma of this module:

* `Langlands.Whittaker.bruhatHeredity`, which proves
  `BruhatHeredityStatement` (module
  `Langlands.Representation.Whittaker.BruhatHeredityProof`);
* `Langlands.Endoscopy.Tempered.weilTransfer`, which proves
  `WeilTransferStatement` (module
  `Langlands.Endoscopy.Tempered.WeilTransferProof`);
* `Langlands.Endoscopy.Generic.germGeometry`, which proves
  `GermGeometryStatement` (module
  `Langlands.Endoscopy.Generic.GermGeometryProof`);
* `Langlands.Endoscopy.Generic.germTest`, which proves
  `GermTestStatement` (module `Langlands.Endoscopy.Generic.GermTestProof`);
* the lemma `Langlands.Endoscopy.Tempered.Splitting.functional_line`
  proved here.

The point of the statement is that no multiplicity bound is assumed for
the source occurrences: the proof derives it from the dimension-one bound
on the Levi.

## Whittaker lines on a summand

`Splitting.functional_line`: let \(R\) be a representation of \(G\) with a
splitting \(D\) (`Splitting`), let \(U\subset G\) be a subgroup with a
character \(\chi\), and assume that the space of \((U,\chi)\)-equivariant
linear forms on \(R\) has dimension one whenever it is nonzero. Then for
each summand \(a\) and all \((U,\chi)\)-equivariant forms
\(\Omega,\ell\) on the summand with \(\Omega\neq0\) there is
\(c\in\mathbb C\) with \(\ell=c\,\Omega\).

Precomposition with the projection `D.proj a` sends forms on the summand to
forms on \(R\) (`functionalsComap`). This map \(f\) is injective, because
`D.proj a` composed with the inclusion `D.inc a` is the identity
(`D.retract`): evaluating \(f(\eta)=f(\zeta)\) at `D.inc a y` gives
\(\eta(y)=\zeta(y)\). Hence \(f(\Omega)\neq0\), the space of forms on \(R\)
is nontrivial, so it has dimension one and is spanned by \(f(\Omega)\)
(`finrank_eq_one_iff_of_nonzero`). Thus \(f(\ell)=c\,f(\Omega)\) for some
\(c\), and injectivity and linearity of \(f\) give \(\ell=c\,\Omega\).

## The source lattice data

Let \(b\) be a fixed class and \(R_b\) the normalized induction of the
inflation of \(\rho_b\). `bruhatHeredity`, applied with the hypotheses
packed in `InducedWhittaker.Cells` (closedness of \(P\) and \(U\), the
compact covering, the limit of compact subgroups, the open kernel and
`HeredityGeometry`) and the smoothness of the inflation of \(\rho_b\),
gives a linear equivalence between the \((N,\xi)\)-equivariant forms on
\(\rho_b\) and the \((U,\chi)\)-equivariant forms on \(R_b\). If the latter
space is nontrivial, so is the former; the Levi hypothesis gives it
dimension one, and the equivalence gives dimension one on \(R_b\).

Applying `Splitting.functional_line` to the splitting \(D_b\) for each
\(b\) gives the proportionality of forms on every occurrence \((b,i)\) of
`occurrenceFamily D`. Together with the lattice data `T.source` at the
distinguished orbit \(a_0\), this is `GermModel.Lattices` for the source
model at \(a_0\).

## The normalization

Write \(E\) for the Weil data `T.forms`. By `T.orbit`, \(\Delta(a_0)\) is
the normalized nilpotent factor \(E.\Delta_{\mathfrak w}/E.\Delta_{\rm
opp}\cdot1\). The second part of `weilTransfer`, applied to the fields of
\(E\), expresses the product \(\kappa\) of `fourierTransferFactor` and this
factor as
\[
 \kappa=\frac{\gamma_\psi(E.Q)}{\gamma_\psi(E.Q')}\,
 \frac{\epsilon_T(\psi)}{\epsilon_{T'}(\psi)},
\]
where \(\gamma_\psi(Q)\) is the Weil index of \(x\mapsto\psi(Q(x))\), and
gives \(\kappa=1\) from the two equalities of `E.Kottwitz`,
\(\gamma_\psi(E.Q)=\epsilon_S(\psi)/\epsilon_T(\psi)\) and
\(\gamma_\psi(E.Q')=\epsilon_S(\psi)/\epsilon_{T'}(\psi)\). This is the
first conclusion of the statement. It shows that the Fourier transfer
factor equals \(\Delta(a_0)^{-1}\), and the proof rewrites the scalar
\(\Delta(a_0)^{-1}\) of the coset identities `T.integrals`
(`CosetIntegrals`) as the Fourier transfer factor, which is the form
`GermGeometryStatement` requires.

## The comparison and its regular test

`germGeometry` is applied to the source model `T.A` on the occurrence
family and the target model `T.B`, with the orbit fibers `T.fiber` and
`T.fiber'`, the source lattice data above, the target lattice data
`T.target`, the Kottwitz condition, `T.orbit`, the coset volumes, the
rewritten coset integrals, the two dimension formulas, the neighborhood
matching `T.matching`, the limit `T.small`, the radius bound `T.radius`,
the common ray `T.ray` and the regular slices `T.slices` and `T.slices'`.
It gives a `GermComparison` \(E'\) with
\(E'.A=T.A\), \(E'.B=T.B\), \(E'.r_0=a_0\), \(E'.\Delta=T.\Delta\),
\(E'.t=(n\mapsto(c^2)^n)\) for the unit \(c\) = `T.c` of the ray, and
Weil data and Lie matching relation heterogeneously equal to `T.forms`
and `LieMatches T.X T.Z`. Finally `germTest`, applied
to \(E'\), gives charts \(C,C'\) with `E'.Realized C C'`.
