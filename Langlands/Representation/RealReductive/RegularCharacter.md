# Regular character functions on `⁰G`

The module `Langlands.Representation.RealReductive.RegularCharacter` defines
`Langlands.RealReductive.IsRegularCharacterFunction π χ μ Θ` for every
`R : RealReductiveGroup 𝔸 G`, with no inner-type or connectedness hypothesis. The
structure `R` is an implicit argument, found from the type of `χ`. The arguments are

- `π : HilbertRepresentation G`, a jointly continuous representation of `G` on a complex
  Hilbert space by bounded operators `π.action g`;
- `χ : R.splitComponent →* ℂˣ`, a character of the split component \(A_G\);
- a measurable structure on \({}^0G\) = `R.zeroGroup` that is the Borel structure of its
  subspace topology (instance arguments `[MeasurableSpace R.zeroGroup]`,
  `[BorelSpace R.zeroGroup]`, as in `HasTraceOn`), and a measure `μ` on \({}^0G\);
- `Θ : R.zeroGroup → ℂ`.

The proposition is the conjunction of three clauses.

1. `ContinuousOn Θ {g : R.zeroGroup | R.IsRegular (g : G)}`: \(\Theta\) is continuous, for
   the subspace topology of \({}^0G\), on the elements of \({}^0G\) whose Weyl
   discriminant \(D_\ell(g)\) is nonzero (`R.IsRegular`, module
   `Langlands.Representation.RealReductive.Regular`).
2. For every `f ∈ TestFunction R χ`, the function \(g \mapsto f(g)\,\Theta(g)\) on
   \({}^0G\) is `μ`-integrable.
3. For every `f ∈ TestFunction R χ`,
   `HasTraceOn π.action R.zeroGroup μ f (∫ g, f g * Θ g ∂μ)`: there is a bounded operator
   \(T\) with \(Tx = \int_{{}^0G} f(g)\,\pi(g)x\,d\mu(g)\), a Bochner integral of an
   integrable function, for every vector \(x\), and \(T\) is trace class with trace
   \(\int_{{}^0G} f\,\Theta\,d\mu\) (module
   `Langlands.Representation.RealReductive.IntegratedOperator`). When `μ` is finite on
   compact sets, `hasTraceOn_iff_integratedOperator` identifies this operator with
   `integratedOperator π μ ⟨f, hf⟩`.

The definition has no clause of covariance under the centre, of uniqueness of
\(\Theta\), of local integrability of \(\Theta\) on all of \({}^0G\), of invariance under
conjugation, or of analyticity on the regular set. It does not require that `π` have
\(A_G\)-character \(\chi^{-1}\) either: `HasTraceOn` is defined for every Hilbert
representation, and a statement about representations with \(A_G\)-character
\(\chi^{-1}\) assumes this as a hypothesis of its own.

## Source

Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*
(1986), §X.1, printed p. 333, defines a global character for an admissible representation
\(\pi\) of a linear connected reductive group: \(\pi(f)\) is of trace class for every
\(f \in C^\infty_{\mathrm{com}}(G)\), and \(f \mapsto \operatorname{Tr}\pi(f)\) is a
distribution. The global character of an irreducible admissible representation is
invariant under conjugation and an eigendistribution of the centre of the enveloping
algebra, an *invariant eigendistribution* (§X.8, printed p. 371). Theorem 10.36, printed
p. 372 (Harish-Chandra's regularity theorem), says that every invariant
eigendistribution on \(G\) is given on all of \(G\) by a locally integrable function
whose restriction to the regular set is real analytic. For the character of such a
\(\pi\) this function \(\Theta\) satisfies \(\operatorname{Tr}\pi(f) = \int_G f\,\Theta\).
The three clauses keep only part of this: continuity on the regular set is a consequence
of the analyticity there, integrability of \(f\,\Theta\) for the tests is a consequence
of the local integrability, and clause 3 is the identity
\(\operatorname{Tr}\pi(f) = \int f\,\Theta\).

## The trace on `⁰G` against `TestFunction R χ`

Knapp integrates over \(G\) against compactly supported tests. When the centre of \(G\)
is not compact, a discrete series is square integrable only modulo the centre, and the
tests are taken compactly supported modulo the centre and covariant under it:
Clozel–Delorme, *Pseudo-coefficients et cohomologie des groupes de Lie réductifs réels*
(1985), remark on printed p. 387, fix a central character \(\chi\) of the representations
and take \(f\) compactly supported modulo the centre and transforming under it by
\(\chi^{-1}\). The test space `TestFunction R χ` (module
`Langlands.Representation.RealReductive.SplitComponent`) follows this convention with the
split component \(A_G\) = `R.splitComponent` in place of the centre and with the names of
the two characters exchanged: its members are the functions \(f\) on \(G\) that are smooth,
satisfy \(f(ag) = \chi(a) f(g)\) for \(a \in A_G\) and \(g \in G\), and whose restriction
to \({}^0G\) has compact support; the representations of interest have \(A_G\)-character
\(\chi^{-1}\). The definition here uses these tests only through their restrictions to
\({}^0G\) and the given measure \(\mu\) on \({}^0G\): for every `R`, the integral in
clause 2, the operator and the trace in clause 3, and the function \(\Theta\) all live on
\({}^0G\).

The description of the source, by support compact modulo the centre and integration over
the quotient, matches this under a product decomposition. Suppose that \(A_G\) is central
and that multiplication \({}^0G \times A_G \to G\) is an isomorphism of topological
groups; `SplitComponentProductStatement` (module
`Langlands.Representation.RealReductive.SplitComponentProduct`) states this for `R` of
inner type (`R.IsInnerType`). Then \({}^0G\) represents \(G/A_G\): since
\(\chi(a) \neq 0\), the support of \(f \in\) `TestFunction R χ` is the product of \(A_G\)
and the support of its restriction to \({}^0G\), so it is compact modulo \(A_G\); and for
\(\pi\) with \(A_G\)-character \(\chi^{-1}\) the function \(f(g)\,\pi(g)\) is invariant
under \(g \mapsto ag\), as \(f(ag)\,\pi(ag) = \chi(a)\chi(a)^{-1} f(g)\,\pi(g)\), so that
integrating it over \({}^0G\) is integrating it over \(G/A_G\).

Without such a decomposition \({}^0G\) need not represent \(G/A_G\). For the orthogonal
group \(G \subseteq \mathrm{GL}_2(\mathbb{R})\) of the form
\(J = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}\), with transpose as involution (the
example in `SplitComponent.md` and `SplitComponentProduct.md`), \(G\) consists of the
\(d(t) = \mathrm{diag}(t, t^{-1})\) and \(J\,d(t)\) for \(t \in \mathbb{R}^\times\),
\(A_G = \{d(t) : t > 0\}\) is not central, and every continuous character of \(G\) has
square \(1\), so \({}^0G = G\) contains \(A_G\) and \(G/A_G\) has four elements. For
trivial \(\chi\), the constant function \(1\) on \(G\) is smooth, invariant under \(A_G\)
and compactly supported modulo \(A_G\), but its restriction to \({}^0G = G\) does not have
compact support, so it is not in `TestFunction R 1`. In this case the definition is read
literally: tests in `TestFunction R χ`, restricted to \({}^0G\), against the measure
\(\mu\) on \({}^0G\).

## Comparison with the Harris similitude group

For the real points \(G\) of the Harris similitude group, the module
`Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientModelReduction` defines
`Langlands.Shimura.KottwitzReal.RealRepresentation.IsRegularCharacterFunction P μ χ Θ`.
There `χ` is a character of the whole centre `Subgroup.center G`, `μ` is a measure on the
norm-one slice, and `Θ : G → ℂ` is a function on all of \(G\). It asks for continuity on
the regular semisimple points (`IsRegularSemisimple`, distinct eigenvalues at every real
place), for the covariance \(\Theta(zg) = \chi^{-1}(z)\,\Theta(g)\) under every central
\(z\), and, for every Harris test `f : TestFunction σ χ`, for the integrability of
\(f\,\Theta\) on the norm-one slice and for `RealRepresentation.HasTrace` with value
\(\int f\,\Theta\,d\mu\). The definition here keeps a function on \({}^0G\) only and has
no covariance clause. The design note `notes/representation/real-reductive-groups-design.md`
plans the covariance under the part \(C(G) \cap {}^0G\) of the centre as a separate
conclusion of the existence statement for discrete series (its item S13.1), and relates
the two predicates through the decomposition \(G = {}^0G \times A_G\) of its item
S1.4 (i), the product decomposition above, for this group (its items D13.1′ and B13.1):
the Harris function is the extension by \(\chi^{-1}\) on \(A_G\) of a
function with the property defined here that is covariant under \(C(G) \cap {}^0G\).

## Comparison with the Lie-group predicate

The module `Langlands.Representation.Archimedean.HarishChandraRegularCharacter` defines
`Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation.IsRegularCharacterFunction I μ Θ`
for an irreducible unitary representation of a Lie group \(G\) with a manifold structure
modelled on `I` and a Haar measure \(\mu\) on \(G\). There \(\Theta : G \to \mathbb{C}\)
is a function on all of \(G\), continuous on the elements regular in the sense of
Harish-Chandra (`IsHarishChandraRegular`: the generalized fixed space of
\(\mathrm{Ad}(\gamma)\) has the least dimension), covariant under the whole centre, and
the tests are the smooth compactly supported functions on \(G\), with the trace of the
integrated operator over \(G\). The definition here is made instead for a linear real
reductive group `R : RealReductiveGroup 𝔸 G` with its regular set from the module
`Regular`, for representations that need not be unitary or irreducible, with \(\Theta\)
a function on \({}^0G\), and with the tests `TestFunction R χ` (smooth on \(G\),
covariant under \(A_G\) by \(\chi\), with compactly supported restriction to \({}^0G\)),
the operator and its trace being integrated over \({}^0G\) against \(\mu\).
