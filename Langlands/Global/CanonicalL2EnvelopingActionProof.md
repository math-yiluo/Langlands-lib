# Enveloping derivatives preserve canonical quotient representatives

`canonicalL2EnvelopingAction` proves `CanonicalL2EnvelopingActionStatement`.
Let \(F\) be a number field and \(G\) a connected reductive group over \(F\),
smooth of relative dimension \(d\). The quotient is the canonical adelic
quotient with its original measure `canonicalMeasure F G`. Take a smooth
vector \(w\) for the right action of the archimedean points on \(L^2\) and a
finite-level slice-smooth function \(f\). Suppose \(f\) is left invariant
under the canonical rational subgroup and represents \(w\) almost everywhere.
Then for every \(D\) in the universal enveloping algebra of the complexified
Lie algebra, \(D\cdot f\) is again left invariant and represents \(D\cdot w\)
almost everywhere. Here \(D\cdot w\) is
`SmoothVectorEnveloping.envelopingAction` and \(D\cdot f\) is
`actualAdelicEnvelopingAction`.

## The representative relation

The proof calls a pair \((v,s)\) of a smooth vector and a finite-level function
*representing* when \(s\) is left invariant under the canonical rational
subgroup and the `Lp` class of \(v\) agrees almost everywhere with
\(q\mapsto s(q_{\mathrm{out}})\). This relation is closed under sums and complex
scalar multiples. Left invariance is preserved because both operations are
pointwise. The almost-everywhere equality is preserved by `Lp.coeFn_add` and
`Lp.coeFn_smul` combined with `Filter.EventuallyEq.add` and
`Filter.EventuallyEq.const_smul`.

## Induction over the enveloping algebra

Both actions are complex algebra homomorphisms. So
\((DE)\cdot w = D\cdot(E\cdot w)\), and likewise for \(f\).
`AdelicGroupPoints.complexEnveloping_induction` proves a property of every
element of the enveloping algebra of \(\mathbb C\otimes_{\mathbb R}\mathfrak g\)
from four cases: the unit, sums, complex scalar multiples, and left
multiplication by the generator \(\iota(1\otimes X)\) of a real tangent vector
\(X\). The proof applies it to the property "\((D\cdot w, D\cdot f)\) is
representing". The unit case is the hypothesis, and the sum and scalar cases
are the closure properties above.

## The real generator

Let \((v,s)\) be representing, let \(X\) be a real tangent vector at the
identity of the archimedean points \(H\), and let \(t\) be the real derivative
`finitePlotSmoothDifferentialAction F G hsmooth X s`.

- `SmoothVectorEnveloping.envelopingAction_ι_tmul` with \(c=1\) shows that
  \(\iota(1\otimes X)\) acts on \(v\) by the Hilbert Lie derivative
  `lieDerivative I R X v`.
- `actualAdelicEnvelopingAction_generator` and
  `actualAdelicComplexDifferential_tmul` show that \(\iota(1\otimes X)\) acts on
  \(s\) by \(t\).
- `evaluate_finitePlotSmoothDifferentialAction` evaluates \(t\) at
  \(\mathrm{pair}(a,b)\) as the derivative at \(1\) of
  \(h\mapsto s(\mathrm{pair}(ah,b))\). Write \(g=\mathrm{pair}(g_\infty,g_f)\)
  by `pair_projections`. Then \(t(g)\) equals `groupDirectionalValue I X`
  applied to the archimedean slice of \(s\) at \(g_f\) and evaluated at
  \(g_\infty\). The identity \(g\,\iota_\infty(h)=\mathrm{pair}(g_\infty h,g_f)\),
  from `pair_mul_right` and the projections of `ofInfinite`, rewrites this as
  the derivative at \(1\) of the scalar orbit \(h\mapsto s(g\,\iota_\infty(h))\)
  in direction \(X\).

*Left invariance.* For \(a\) in the canonical rational subgroup,
\(s(a g\,\iota_\infty(h)) = s(g\,\iota_\infty(h))\) for every \(h\), by
associativity and the left invariance of \(s\). The two scalar orbits are
equal functions, so \(t(ag)=t(g)\).

*Almost-everywhere equality.* The slices of \(s\) are smooth by
`finitePlotSmoothSlice`. `canonicalL2LieDerivative` (the proof of
`CanonicalL2LieDerivativeStatement`) applies to \(v\), the function \(s\),
the left invariance of \(s\), the smooth slices and the representative
equality. It identifies `lieDerivative I R X v` almost everywhere with
\(q\mapsto\) `groupDirectionalValue` of the slice of \(s\) at the finite
component of \(q_{\mathrm{out}}\), evaluated at its archimedean component. By
the slice formula above this function is \(q\mapsto t(q_{\mathrm{out}})\)
everywhere.

So \((\iota(1\otimes X)\cdot v, \iota(1\otimes X)\cdot s)\) is representing,
which is the generator case of the induction.

## Correspondence with the source

The source is Getz–Hahn, *An Introduction to Automorphic Representations*
(`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`).

- §4.2 display (4.1) (printed p. 106, PDF p. 121) defines the derivative of a
  smooth function along \(X\in\mathfrak g\) through right translation by
  \(\exp(tX)\). The display after (4.2) (printed pp. 106–107, PDF
  pp. 121–122) defines \(\pi(X)\varphi\) as the derivative of
  \(\pi(\exp(tX))\varphi\). Lemma 4.2.6 (printed p. 108, PDF p. 123) shows that
  this gives a Lie algebra representation on smooth vectors, which then extends
  to the enveloping algebra.
- The proof of Lemma 4.2.6 relates a smooth vector to functions on the group
  through the \(\mathfrak g\)-equivariant map \(I_\lambda\), display (4.5).
  The Lean proof proves instead a direct analogue on the automorphic quotient:
  the enveloping action on smooth \(L^2\) vectors is compatible with the
  enveloping action on their function representatives.
- The proof of Theorem 6.6.4 (printed p. 172, PDF p. 186) views the vectors
  of a discrete automorphic representation as functions on the automorphic
  quotient. The statement shows that this identification of Hilbert vectors
  with functions is compatible with the two enveloping actions.

Both derivatives in the Lean proof are manifold derivatives at the identity of
orbit maps, `mfderiv` in `lieDerivative` and `mvfderiv` in
`groupDirectionalValue`, taken in the tangent direction \(X\) for the Lie
group structure on the archimedean points. They are not defined as
derivatives along \(\exp(tX)\). By the chain rule the two agree along any
curve through \(1\) with velocity \(X\), such as \(t\mapsto\exp(tX)\).
The October 2026 errata
(`getz-hahn-2024-errata-2026-10`) contain no correction to the passages cited
above.
