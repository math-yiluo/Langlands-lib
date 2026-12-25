# Simple data supporting one parameter: proof

`Langlands.Stabilization.Global.heckeDeterminant` proves
[`HeckeDeterminantStatement`](HeckeDeterminant.md), the character obstruction of
Arthur, *The Endoscopic Classification of Representations*, pp. 148–149,
(3.4.6)–(3.4.7), together with the bound on the simple data that it leaves, and
the bound for the two embeddings of Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, p. 93.

Fix a simple family `J`, a parameter \(\psi\), determinant data `D` for `J`
and a character \(\eta_\psi\) with `P.HasDeterminant ψ ηψ`.

## Rigidity of one Hecke character

`heckeCharacter_eq_of_eventually`: let \(\chi,\eta\) be Hecke characters of
\(F\) such that at almost every finite place \(v\) both are unramified and
\(\chi_v(\varpi)=\eta_v(\varpi)\) for every \(\varpi\) of valuation
\(\exp(-1)\). The exceptional places form a finite set \(S\)
(`Filter.eventually_cofinite`). Outside \(S\) the one-factor Euler polynomials
\(1-\chi_v(\varpi)X\) and \(1-\eta_v(\varpi)X\) agree. So
`Langlands.Automorphic.Unramified.heckeEulerProductRigidity`, applied with
\(r=s=1\), gives a bijection of `Fin 1` matching the two families, and hence
\(\chi=\eta\).

## The determinant obstruction

`notMem_range_transfer`: let `T` be a transfer into the ambient stage `Z` with
`T.HasDeterminant P η` and \(\eta\ne\eta_\psi\). Suppose `T.transfer.val c' =
P.c ψ`. By the graph property of `HeckeTransfer.transfer` the classes are
`Related`: there are families \(b'\) at \(S'\) and \(b\) at \(S\) with
\(b'\) representing \(c'\), \(b\) representing \(c(\psi)\), and
`T.Matches b' b`. Since \(c(\psi)\) is the class of `P.family ψ`, the
`Quotient.exact` of the equality of classes says that \(b\) and `P.family ψ`
agree at almost every place (`HeckeSpectrum.almostEqual`).

We show \(\eta=\eta_\psi\) by the rigidity above, which is a contradiction.
At almost every finite place \(v\) all of the following hold together: the
conditions of `T.HasDeterminant P η` and of `P.HasDeterminant ψ ηψ` at \(v\)
(in particular both characters are unramified at \(v\)), the matching of \(b'\)
and \(b\) at \(v\), the agreement of \(b\) with `P.family ψ` at \(v\), and
\(v\notin\) `T.bad`, \(S'\), \(S\), `P.bad ψ`. Fix such a \(v\) and a
uniformizer \(\varpi\). `FrobeniusEmbedding.Matches` gives an element \(x\)
of the endoscopic subgroup of the embedding at \(v\) and a semisimple Frobenius
lift \(z\) of the ambient L-group with \(x=(z,\mathrm{Frob})\) and class of
\(z\) equal to the value of \(b\), hence to the value of `P.family ψ`, at
\(v\). Choose a place \(w\) of \(K\) above \(v\) (the instance
`finitePlacesAbove_nonempty`), with standard coordinates \(j\) and residue
degree \(f\). Let \(M\) be the \(j\times j\) submatrix of \(z^f\). Then:

- `T.HasDeterminant` gives \(\det M=\eta_v(\varpi)\), since
  \((z,\mathrm{Frob})=x\) lies in the endoscopic subgroup;
- `HeckeParameter.satake` gives that the characteristic polynomial of \(M\) is
  the Satake polynomial `LinearParameters.polynomial` of \(\psi\) at \(w\);
- `P.HasDeterminant` gives \((-1)^N\) times the constant coefficient of that
  polynomial equals \(\eta_{\psi,v}(\varpi)\).

Since \(M\) has size \(N\), `Matrix.det_eq_sign_charpoly_coeff` gives
\(\det M=(-1)^N\,\mathrm{charpoly}(M)_0\), so
\(\eta_v(\varpi)=\eta_{\psi,v}(\varpi)\).

## Vanishing over an excluded class

Let \(q\) be a map of classes and \(c\notin\operatorname{range}q\).

- `parts_notMem`: no isotypic part lies in `HeckeDiscrete.parts q t c`. A part
  there is an ordinary part of an element \(a\) of a joint fibre
  `HeckeJoint.fibre (q ∘ classOf) t c` at some level, and every such \(a\)
  satisfies \(q(\mathrm{classOf}(\text{family } a))=c\), so \(c\) would lie
  in the range of \(q\).
- `operator_eq_zero`: the selected space `space (D.parts q t c)` is the closure
  of the supremum of these parts, an empty supremum. It is contained in the
  closed subspace \(\bot\) (`Submodule.topologicalClosure_minimal`), so it is
  a subsingleton, and so is the space of its continuous endomorphisms. Hence
  `HeckeDiscrete.operator q t c f = 0`.
- `component_eq_zero`: `HeckeStage.component q C c f` is the coefficient at
  \(c\) of `Finsupp.mapDomain q (C f)`, which is zero by
  `Finsupp.mapDomain_of_notMem_range`.

`excluded` assembles `SimpleFamily.Excluded ψ e` for a simple datum \(e\) with
\(\eta_e\ne\eta_\psi\), using `D.image e` for `T.HasDeterminant`. With
\(q\) the transfer of \(e\) and \(c=c(\psi)\), the field `outside` is
`notMem_range_transfer`. The field `empty` is `parts_notMem` for every radius.
The fields `components` and `invariant` (a value of `HeckeParameter.form`) are
`component_eq_zero`, and so is `stable`. There `HeckeSystem.contribution` uses
`id ∘` the transfer, which has the same range. In `trace`, `traced` is
`B.iota e` times the operator trace of `HeckeDiscrete.operator`, and that
operator vanishes, so `operatorTrace_zero` applies.

## The two bounds

First clause. Let \(U_0\) be the set of simple data \(e\) with
\(\eta_e=\eta_\psi\). On \(U_0\) the label `D.orthogonal` is injective, because
`D.distinguish` makes \(e\mapsto(\eta_e,\text{orthogonal}_e)\) injective. So
\(U_0\) is finite (`Set.Finite.of_finite_image`), and \(U\) is its
`toFinset`, with the required membership criterion. By
`Finset.card_le_card_of_injOn` into `Finset.univ : Finset Bool`,
\(|U|\le2\). If \(\eta_\psi\ne1\) or \(N\) is odd, then two elements \(a,b\)
of \(U\) satisfy \(\eta_a=\eta_b=\eta_\psi\), and `D.unique` gives \(a=b\), so
\(|U|\le1\) (`Finset.card_le_one`). A datum outside \(U\) has
\(\eta_e\ne\eta_\psi\). By `excluded` its fibre is empty at every radius, in
particular at \(t(\psi)\), which is `CoversParameter ψ U`.

Second clause. An embedding of the simple data into `Bool` makes them a finite
type (`Fintype.ofInjective`), and \(U\) is `Finset.univ`. Its cardinality is at
most `Fintype.card Bool = 2` by `Fintype.card_le_of_injective`, and
`CoversParameter` holds vacuously.

## Declarations

Public: `Langlands.Stabilization.Global.heckeDeterminant`.

Private: `heckeCharacter_eq_of_eventually`, `notMem_range_transfer`,
`parts_notMem`, `operator_eq_zero`, `component_eq_zero`, `excluded`.

## Dependencies

- `Langlands.Stabilization.Global.HeckeDeterminant` (the statement). Through its
  imports it also supplies the instance `finitePlacesAbove_nonempty` of
  `Langlands.Global.AdelicFunctoriality.LocalDegree`.
- `Langlands.Automorphic.Unramified.HeckeEulerProductRigidityProof`
  (`heckeEulerProductRigidity`).
- `Langlands.Analysis.OperatorTraceProof` (`operatorTrace_zero`).
