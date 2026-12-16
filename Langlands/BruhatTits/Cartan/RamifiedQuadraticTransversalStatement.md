# A quadratic centralizer in relative rank one

`RamifiedQuadraticTransversalStatement` gives a criterion for using precisely
\(1,e(w)\) in Renard's choice of Cartan representatives. Let \(F\) be any
nonarchimedean local field, \(G\) a connected reductive group over it and
\(i:S=\mathbf G_m\to G\) a maximal split torus with relative roots
\(t\mapsto t^{\pm 2}\). Use the identity cocharacter and the positive
valuation convention. Write \(C\) for a `CentralizerDatum i`, with
centralizer \(Z\) and inclusion \(s:S\to Z\).

Let \(E/F\) be a degree-two field extension. The fields can lie in independent
universes. Two predicates specify how a multiplicative equivalence
\(e:E^\times\simeq Z(F)\) presents the centralizer.

* `ContinuousCentralizerParametrization C e` means that \(e\) is continuous
  from the units of the spectral normed field `LocalField.FiniteExtension.normedField F E`
  to the canonical rational point topology. The closed inclusion of \(Z\) in
  the affine group \(G\) supplies affineness. This predicate works for any
  finite extension and does not require continuity of the inverse.
* `RespectsSplitScalars C.s e` means that restricting \(e\) to scalar units
  gives exactly \(s(F)\) under the usual identification of \(S(F)\) with
  \(F^\times\). This predicate also makes sense for any field extension
  and any map from \(\mathbf G_m\) to a group scheme.

Assume these two conditions and take \(w\in E^\times\) with
\(\operatorname{ord}_F N_{E/F}(w)=1\). There is no separability assumption.
Write \(D\) for `dominantCentralizer` and \(R=\{1,e(w)\}\). The first
conclusion `IsChamberCompatibleTransversal` says that \(R\) maps bijectively
to the quotient of the actual rational character valuation image of \(Z(F)\)
by the image of \(S(F)\), lies in \(D\), and satisfies
\((C_0 R)\cap D=C_0^+ R\). The second identifies \(C_0\cap D\) exactly with
\(\{e(\pi^n):n\in\mathbb N\}\), where the scalar \(\pi\) is
`SplitTorusValuation.uniformizerUnit F`. The exponent zero is included.

## Origin

Renard, *Représentations des groupes réductifs p-adiques* (9 July 2026),
V.3.21 and V.3.23, printed pp. 116–117, PDF pp. 122–123, specifies the
nonnegative chamber and the desired equality for the finite representatives.
The source is `renard-2026-representations-groupes-reductifs-padiques`,
SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

The criterion here is derived from those definitions and the rank-one
calculation in [the discussion of the group in the ramified unitary example](../../../notes/renard/v53-subalgebra-finiteness-counterexample.md#the-group).
It isolates the input that makes the two representatives work. The order of
the quadratic norm takes the value two on the split uniformizer and one on
\(w\), so parity distinguishes the classes and both translates have the same
nonnegative cutoff. The statement assumes the centralizer coordinates and
makes no assertion about their construction for a particular group.
