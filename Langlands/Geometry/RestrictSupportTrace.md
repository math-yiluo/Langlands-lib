# Restricting the trace class to an open in the support

Let \(c\) be an endocorrespondence of a separated, quasi-compact scheme
locally of finite type over a field of prime characteristic distinct from
\(\ell\). Its coefficient is a bounded constructible complex with
\(\overline{\mathbf Q}_{\ell}\)-coefficients. Write \(j\colon C'\to C\)
for an open in the support, \(F\) and \(G\) for the original and restricted
fixed loci, and \(g\colon G\to F\) for the induced open immersion.

`Correspondence.TraceClassRestrictSupportStatement` identifies the trace
class of the restricted correspondence with the Borel–Moore restriction
along \(g\) of the original trace class. The statement formalizes the
compatibility of the trace map with restriction to an open in the support
in Varshavsky, *Lefschetz–Verdier trace formula and a generalization of a
theorem of Fujiwara*, §1.2.6. [Source](https://arxiv.org/abs/math/0505564v2)

The proof uses the diagonal specialization of the supported class,
precomposed with the pullback unit isomorphism to give it source
\(d_!\mathbf 1\) for the fixed locus map \(d\) to the base of the
correspondence. Vertical base-change pasting compares the specializations
for \(F\) and \(G\). Compatibility of the open counit with base change
identifies the resulting map on units with the extension by zero counit
for \(g\), pushed forward along \(d\).

Transposing along the exceptional adjunctions transports the composition
isomorphism for the lower shrieks to the one for the upper shrieks. The
open counit transposes to the inverse exceptional unit isomorphism.
Associativity of the dualizing complex identifications then yields
`Correspondence.traceClass_restrictSupport`.

`Correspondence.localTerm_liftPoint_restrictSupport` applies this equality
at a rational fixed point open in both fixed loci. The two lifted points
agree after composing with \(g\), so functoriality of restriction
identifies their Borel–Moore sections on the point. The point
normalization sends these sections to the same local term.
