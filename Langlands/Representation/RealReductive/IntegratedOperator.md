# Integrated operators and traces on subgroup test functions

`HasIntegratedOperator π H μ f T` restricts the test \(f\) and action
\(\pi\) from \(G\) to \(H\), with a measure on the Borel σ-algebra of the
subspace topology. For every vector \(x\) in the complex Hilbert space it
requires Bochner integrability of \(h\mapsto f(h)\pi(h)x\) and the equality
\[
T x=\int_H f(h)\pi(h)x\,d\mu(h).
\]
This is the vectorwise form of Knapp's integrated operator in
*Representation Theory of Semisimple Groups* (1986), §III.4, p. 56,
with the domain of integration generalized from the group to a subgroup.
`HasTraceOn π H μ f c` asks for such an operator \(T\) that is trace class
with trace \(c\), as in Knapp, §X.1, pp. 333–334. It uses `IsTraceClass`
and `operatorTrace` in `Langlands.Analysis.OperatorIdeals`.

`HasTwistedTraceOn π H μ f B c` asks for trace \(c\) of the trace class
operator given vectorwise by the Bochner integral of \(f(h)\pi(h)(Bx)\),
with integrability for every \(x\). When the untwisted bounded operator
\(\pi(f)\) exists, evaluating it at \(Bx\) gives the twisted operator
\(\pi(f)B\). This yields Clozel's
\(\operatorname{tr}(\rho(\phi)I_\theta)\) in *Représentations galoisiennes
associées aux représentations automorphes autoduales de GL(n)* (1991),
§3, eq. (3.16) on p. 113 and Proposition 3.7 on p. 114. The vectorwise
formula agrees with `Langlands.Shimura.ClozelRealPlace.HasTrace` on
restriction of the test and action to \(H\). The whole-group \(GL_n(\mathbb C)\) formula
uses the natural identification of the top subgroup with the group.
Setting \(B=1\) gives `HasTraceOn` by unfolding.

## The slice operator

`integratedOperator π μ f` integrates a test `f : TestFunction R χ`
over \(H=R.\mathrm{zeroGroup}\), denoted \(^{0}G\), for \(\mu\) finite on
compact sets. In the split-central quotient interpretation the test has
covariance \(f(ag)=\chi(a)f(g)\) and the representation has split character
\(\chi^{-1}\). The two scalars cancel, so
\(f(ag)\pi(ag)x=f(g)\pi(g)x\). Thus the integrand is a function on \(G/A_G\).
When the slice identifies with \(G/A_G\) and carries the chosen quotient
measure, its integral computes the quotient integral. This is the
covariance convention of Kottwitz, *On the λ-adic representations associated
to some simple Shimura varieties* (1992), §§3–4, used in the trace formula
(4.1), p. 660. The bounded slice operator itself is defined for any
`HilbertRepresentation G` and a Borel measure on \(^{0}G\) finite on
compact sets.

Smoothness of \(f\) gives continuity, and joint continuity of the action
gives continuity of each orbit. Their product has compact support on
\(^{0}G\), giving `integrable_testFunction_action`. Additivity and scalar
linearity of the Bochner integral give a linear map. Each vector's orbit is
bounded on the support of the slice test. Banach–Steinhaus bounds the
operator norms of the actions there by a single constant \(C\).
The vectorwise integral then has norm at most
\(C(\int_H |f(h)|\,d\mu(h))\|x\|\). The declaration
`integratedOperator_apply` gives its formula and
`hasIntegratedOperator_integratedOperator` verifies the defining predicate.
Extensionality of continuous linear maps identifies any witness with
`integratedOperator π μ f`, giving `hasTraceOn_iff_integratedOperator`.

The slices for \(GL_n(\mathbb R)\) and \(GL_n(\mathbb C)\) are
\(\{g:|\det g|=1\}\). For the Harris norm-one slice,
`Langlands.Shimura.KottwitzReal.RealRepresentation.HasTrace` has the
same formula as `HasTraceOn` with \(H=\mathrm{normOne}(\sigma)\).
The construction of the bounded operator follows
`RealRepresentation.integratedTestFunction` in
`Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction`.
