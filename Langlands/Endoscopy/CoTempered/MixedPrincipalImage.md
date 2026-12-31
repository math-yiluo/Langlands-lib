# Reverse principal transfer in AGIKMS §7.6

The matching equation sees stable orbital values. The comparison of factors
sees characters of the full group restricted to connected tests. In even
orthogonal type one can change the former by projecting a test and preserve
the latter. `MixedPrincipalImage.Statement` states two conditional results
using this distinction, `ChartStatement` and `FactorStatement`. The module
proves the supporting evaluation, obstruction and nonvanishing lemmas.

## Domains of the existing equations

Use \(a\) for a source packet key and \(b\) for the key after the signed
change. At either key, *forward* starts with a twisted GL test. *Reverse*
starts with a connected test on the classical group.

* `MixedAllSource.ToGL D a` quantifies over **every** `ConnectedTest`.
  This is a full-group test vanishing off the identity subgroup. In
  particular a compactly supported locally constant function on the open
  subgroup is allowed by extension by zero. `FromGL D b` asks for a connected
  partner for every GL test. `PrincipalComparison` conjoins `ToGL` with a
  square-one scalar, `KeyChange` and `PrincipalAubert` for its twisted action.
* `MixedAllMatching.Germs` asks for reverse local partners of every
  `y : E.testSpace S.χ`. Its forward clause is conditional on `marked`.
  `MatchingData.ordinary` gives the trivial projected chart and character,
  so `test M.ordinary` reads an arbitrary Schwartz–Bruhat function here.
  `MatchingData.Matches` compares the stable orbital with the twisted row
  for **each** `p : N.rows E`. These are regular points with geometrically
  strong projection, including a row even if its rational matching locus
  is empty. Such an empty row requires zero on the stable side.
* In `MixedChartedKeys`, `MixedKeyRows.ChartedKeys.uses` and `uses'` are
  `UsesMatchingData` for the same \(M\). They pull back the GL test via
  \(C\) and the restriction of the connected test via \(J\), and likewise
  via \(C',J'\). `connects` identifies the connected charts along the
  group equality. No orbit of the outer action has been collapsed by these
  equations. Even `PacketTable.Side.PrincipalImage` in `LocalAubertOverlap`
  asks for an actual partner of the given test.

## Projection and range in the chart

Use `LocalGroup.ComponentChoice.average` with the packet's fixed choice.
At index one this is the identity. At index two `Reflection` specifies
\(\epsilon\) outside the subgroup with \(\epsilon^2=1\) and
\(y\epsilon=\epsilon c_A(y)\). Restrict to the identity subgroup, take
\(P_A h=(h+h\circ c_A^{-1})/2\) there, and extend by zero. Here `act A`
is \(c_A\), or the identity in the connected case. The square relation
makes the action involutive and the average idempotent. The packet, its
occurrences, pairings and representative are held fixed throughout.
The abstract reflection records the action. Identifying it with the chosen
representative in the packet normalization is part of a concrete realization.
There is no assertion of invariance of the pairing under changing that choice.

Write \(S_p(y)\) for `stableValue M p y` and \(R_p(f)\) for the twisted
matching row. `Symmetry M τ c` requires involutions \(c\) on the rational
group and \(\tau\) on **all** retained rows with underlying point \(c(p)\),
and requires the normalized equalities

\[
 S_p(y\circ c^{-1})=S_{\tau p}(y),\qquad R_{\tau p}(f)=R_p(f).
\]

These are inputs on the actual measures and factors. In particular a
permutation of geometric classes alone does not suffice. `Symmetry.necessary`
substitutes a match in the second equality. `Symmetry.average` uses linearity
of the orbital and the first equality to obtain
\(S_p(P_c y)=(S_p(y)+S_{\tau p}(y))/2\).
`Symmetry.fixed_average` interchanges the two summands.

`GermsOnImage M τ marked` requires the reverse germs only when the stable
values of the single input are fixed by \(\tau\). It keeps the common
parameter, the compatibility along the norm locus and the entire marked
forward clause. `germs_of_all` forgets the excess reverse cases.
For `ChartStatement` use `UsesMatchingData` at one key and these germs.
The marked forward implication needs no symmetry. For reverse transfer also
require `Symmetry` and \(J(cz)=c_A(Jz)\). With
\(j(h)=J^*(h|_{G^\circ})\) the asserted dictionary is

\[
 j(P_A h)=P_c j(h),\qquad
 (\exists f,\ f\text{ matches }h)
 \ \Longleftrightarrow\
 \forall p,\ S_{\tau p}(j(h))=S_p(j(h)).
\]

It also gives the half-sum formula in these coordinates and partners for
every \(P_c y\) on the rational chart and every \(P_A h\) at the packet key
(`Reverse D a A`). Fixed **values** suffice, even without pointwise
invariance of \(j(h)\). `reverse_of_all` specializes the original reverse
implication to these tests. `reverse_connected` gives equivalence at index
one.

The reason for the sufficiency direction is local gluing for one fixed
stable test. `Stable.support` gives a compact bound on the parameter values
where its orbital family is nonzero. Apply `glueEvaluations` to the twisted
rows, cutting their source partners by clopens pulled back through the orbit
parameter. The common label makes the cutoff constant on each norm locus.
Only the initial stable test needs the invariance check. In the forward
direction cut the local stable partners using the stable parameter and use
the compact bound from the GL test. Inverse chart pullbacks and extension
by zero then give partners at the packet key. The germ hypothesis bears
the range assertion beyond the necessary symmetry, including any vanishing
or compatibility constraints at exceptional rows.

### A separating regular test

On the split \(\mathrm{SO}_2(\mathbf Q_5)\) write the diagonal element as
\((u,u^{-1})\). Interchanging the isotropic lines sends \(u\) to \(u^{-1}\).
Take \(u=2\), \(u^{-1}=1/2\) and the indicator of \(2+5\mathbf Z_5\).
The residues are \(2\) and \(3\). These are distinct regular torus classes,
each with point orbital for unit quotient mass. Suppose both are retained
as strong rows with the stated symmetry. The indicator gives \(1,0\), so a
single GL test cannot match it. Its average gives \(1/2,1/2\) and has
invariant values on all rows. `separating_test` proves this obstruction
and the two averaged evaluations for any such compact clopen separation,
using no lifting assumption. A partner for the average follows under
`ChartStatement` and its hypotheses. This example tests the range condition
without assuming a general surjectivity theorem for this torus.

## From a projected match to a factor on every test

`FixedCharacters` requires equality on \(P_A h,h\) for each full-group
character. `fixed_of_trace` extracts this from `LateComponentTraceStatement`
with regular Haar measure. It does not require a single irreducible
constituent on \(\mathrm{SO}\) to be fixed. `evaluations` substitutes the
character equality in every occurrence of the packet distribution at
\(s+s_\psi\), with the original inverse component index. It also gives
equality for any finitely supported realization and, using
`MixedAllFactors.VirtualAt J a`, for its virtual realization at zero.
Indeed each virtual term there is the sign times the full character of
the dual. No extra factor of two enters the signed comparison.

`FactorStatement` takes `TransportMatchingStatement`, the two packet sides,
the source choice \(A\), the actual `KeyChange X` with scalar \(\beta\),
a dual equivalence agreeing heterogeneously with `J.dual`, the square-one
conditions on the signs and \(\beta\), both ECR1 identities, source
`PrincipalAubert` for `X.twisted`, `VirtualAt`, `FixedCharacters` and
`Reverse`. Its conclusion prescribes the dual, sign and \(\beta\) of a
`MixedPairing.Factor` and `MixedFactorSign.SignedIdentity` for `X.Y.cuts`.

To see the mechanism, carry an arbitrary target connected test back along
`X.hg` and average once at the source. Apply `Reverse` and `KeyChange.key`
to that genuine match and the **same averaged test** transported to the
target. The GL coordinate change, equality of Haar measures and terminal
identity of `X` give `X.twisted f` equal to \(\beta\) times the target
extended trace on the transported GL test. Source ECR1 identifies the
realization of `virtualPacket` at \(0+s_\psi\) on all matching pairs.
`PrincipalAubert` therefore expresses `X.twisted f` by its virtual realization
at zero, which `VirtualAt` expands into `MixedPairing.transformed`.
Target ECR1 supplies the target connected value. The source character
equality also applies to every target label after transport by the group
equality. Removing both averages gives `Factor.compare` on the original
arbitrary test. Finally `X.terminal`, target ECR1 and this comparison give
the signed identity on **every actual target match**. The sign of the GL
cuts and the individual duality signs play separate roles.

## Application in the mixed induction

1. At the two marked positive labels \(0\) and
   `s₁ = T.move.symm (P.p.component P.p.flipAll)` use the whole and truncated
   `PositiveRows` respectively. `MixedAllSource.Data.matching` and
   `MixedAllCharts.Data.matching` ask for raw source `ToGL` and target
   `FromGL`. `MixedAllBranch.Inputs.principal` asks for the two ECR1
   identities and raw source lifting. Keep the ECR1 identities. Apply
   `ChartStatement` with `uses` for `Reverse` at the source and `uses'`
   for the marked forward clause at the target. Obtain `FixedCharacters`
   at the source and apply `FactorStatement` with the signed change of keys
   for that row.
2. For `Inputs.nonvanishing` and `nonvanishing'` at the targets it suffices
   to exhibit **one** matched pair with nonzero `connectedValue` per target.
   `nonvanishing` converts a match with nonzero `extendedTheta` by ECR1.
   Thus forward lifting of a detecting GL test suffices. Retain the signed
   identity for `MixedFactorSign.beta_eq`.
3. At labels distinct from both marks use the same factor implication on
   positive sides of nonzero degree and on negative sides of nonzero degree
   with non-co-tempered target. These are the principal alternatives in
   `otherPos`, `otherNeg` through `MixedAllFactors.Input`, `NegativeInput`,
   and in `MixedAllSource.Data.pos`, `neg` through `PrincipalComparison`.
   Keep the degree-zero and co-tempered comparisons, including the marked
   negative cases, as given.
4. In the chart construction keep `MixedAllCharts.Charted`, the common
   `ChartedKeys`, the ordered families and the source Levi hypotheses.
   In the marked and other occurrences of `MixedAllMatching.AtKeys` used by
   `MixedAllScope.DistinctRows`, supply the restricted germs and symmetry
   in place of all-test germs. Use `Reverse` and `FixedCharacters` in
   place of the `ToGL` field also in the nonmarked `MixedAllCharts.Side`
   construction. These are changes to the hypotheses needed for the
   invariant-image application. The original all-test statements remain
   available under their original assumptions. The projected conclusions
   alone cannot instantiate those stronger records.
5. Feed the resulting positive and negative factors, their dual and sign
   equalities and the original group equalities into `MixedComparisonStatement`
   with the unchanged `MixedAllFactors.Conditions` data. Use
   `irrEquiv` and `irrEquiv_heq` with surjectivity to supply the dual
   equivalences. `MixedComparison.comparison` assembles the comparison
   with the determinant and sign conditions. The ambient ECR2 test and
   each part of its decomposition retain `Support` at the specified label,
   including the outside component when required. There is no averaging
   of that ambient test or interchange of the ordered factors.

## Mathematical sources

* J. Arthur, *The Endoscopic Classification of Representations*, AMS
  Colloquium Publications 61 (2013), §2.1, pp. 56–57, especially the
  invariant image on p. 56 and the compatibility in Proposition 2.1.1.
  The distinction between simple data and the nonelliptic failure of
  surjectivity matters here. The abstract chart retains explicit local
  existence hypotheses. PDF SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez and S. W. Shin,
  arXiv:2410.13504v3, §1.6, pp. 21–23, (ECR1), (ECR2) and Remark 1.6.2,
  especially (2)–(3) for the fixed identification and half sum. The proof
  of Lemma 4.4.4(1), p. 90, gives the signed principal identity on matching
  pairs. §7.6, Lemma 7.6.2, p. 135, is the mixed comparison application.
  The two conditional implications above express the passage between
  these conventions in the packet table and rational chart formalism.
  PDF SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
