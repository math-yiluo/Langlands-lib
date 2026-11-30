# Fixed-level approximation by compact-finite smooth vectors

The theorem `adelicL2FiniteVectorDerivativeDensity` proves
`AdelicL2FiniteVectorDerivativeDensityStatement`.

## Scope

Let \(F\) be a number field and \(G\) an affine group scheme over
\(\operatorname{Spec} F\), locally of finite type, connected reductive
(`IsConnectedReductive`) and smooth of relative dimension \(d\). The
infinite adelic points \(G(F_\infty)\) are a real Lie group through
`smoothChartedSpace` and `smoothLieGroup`: the charts are the algebraic
base-change charts at each infinite place, modelled on
`smoothModel F d`, the product over the infinite places \(v\) of
\(F_v^d\). The Hilbert space is \(L^2([G])\) for `canonicalMeasure`, the
quotient Haar measure on the canonical quotient
\([G] = A_G G(F) \backslash G(\mathbb A_F)\), and \(R\) is its right
regular action `canonicalL2BoundedRightAction`. Write \(\iota_\infty\)
and \(\iota_f\) for the inclusions of the infinite and finite adelic
factors and \(\pi = R \circ \iota_\infty\) for the archimedean action.
`DerivativeSmoothVectors` is the space of smooth vectors of \(\pi\) with
the topology induced by all their Lie word derivatives, the empty word
giving the original \(L^2\) vector.

Fix a compact subgroup \(K\) of \(G(\mathbb A_F)\), a closed subspace
\(V\) of \(L^2([G])\) invariant under \(R\), an open subgroup \(L\) of the
finite adelic points, and \(w\) in `DerivativeSmoothVectors`. If
\(w \in V\) and \(w\) is fixed by \(R(\iota_f(l))\) for every \(l \in L\),
then \(w\) is a limit, in that derivative topology, of smooth vectors of
\(V\) that are fixed by the same \(L\) and are finite vectors in the sense
of `IsCanonicalL2FiniteVector` for \(K\).

## The averaging group

Let \(C = K \cap \ker(\mathrm{finite})\), the elements of \(K\) whose finite
adelic component is trivial. It is compact, as the intersection of \(K\)
with a closed subgroup, and it carries the Haar measure
`Langlands.Analysis.compactProbabilityHaar`, normalized to total mass
\(1\). The map
\(r : C \to G(F_\infty)\) taking the infinite component is a continuous
homomorphism with \(\iota_\infty(r(c)) = c\) (by `pair_projections`, since
the finite component of \(c\) is \(1\)); hence \(\pi(r(c)) = R(c)\).

## Approximation in the derivative topology

Let \(S\) be the continuous functions \(a : C \to \mathbb C\) whose left
translates span a finite-dimensional space
(`CompactRepresentativeWeights.finiteWeights`). By
`dense_archimedean_finiteWeights`, which applies because \(C\) has trivial
finite components, \(S\) is uniformly dense in \(C(C, \mathbb C)\). For
\(a \in C(C,\mathbb C)\) let \(A(a)\) be `orbitWeightAverage`, the smooth
vector whose underlying \(L^2\) vector is the Bochner integral
\[
  A(a) = \int_C a(c)\, R(c)\, w \, d\nu(c)
\]
(`toSmooth_orbitWeightAverage` together with \(\pi(r(c)) = R(c)\)).
Since \(r(1) = 1\), `smoothVector_mem_closure_dense_orbitAverage` places
\(w\) in the closure of \(A(S)\) in `DerivativeSmoothVectors`. By
monotonicity of closure it remains to check that each \(A(a)\) with
\(a \in S\) has the three required properties.

## The subspace, the level and finiteness

*Membership in \(V\).* The orbit \(c \mapsto R(c)w\) is continuous
(`continuous_canonicalL2RightAction_orbit`), so the integrand of \(A(a)\)
is continuous on the compact space \(C\) and integrable. Each value
\(a(c)\, R(c)\, w\) lies in \(V\) by invariance, and a closed convex set
contains the Bochner integral of an integrable function with values in it
(`Convex.integral_mem` for the real convex set underlying \(V\)).

*The level.* For \(l \in L\), the bounded operator \(R(\iota_f(l))\)
passes inside the integral (`ContinuousLinearMap.integral_comp_comm`).
The elements \(c = \iota_\infty(r(c))\) and \(\iota_f(l)\) commute
(`factors_commute`), so
\(R(\iota_f(l))\,R(c)\,w = R(c)\,R(\iota_f(l))\,w = R(c)\,w\), and the
integral is unchanged.

*Compact finiteness.* The same open subgroup \(L\) witnesses the
finite-level clause of `IsCanonicalL2FiniteVector`. For the
compact-finite clause, `isFiniteVector_orbitWeightAverage` shows that the
averaging map intertwines left translation of weights with the action of
\(C\) through \(r\), so the \(C\)-orbit of \(A(a)\) spans a
finite-dimensional space because the left-translation orbit of \(a\)
does. Each \(k\) in the infinite adelic points with
\(\iota_\infty(k) \in K\) gives an element \(c = \iota_\infty(k)\) of \(C\)
(`finite_ofInfinite`), and \(R(\iota_\infty(k))A(a) = \pi(r(c))A(a)\) lies
in that orbit span (`action_mem_orbitSpan`). Hence the span required by
`IsCanonicalL2FiniteVector` is a subspace of a finite-dimensional space.

## Original source

The averaging argument is the \(K\)-finite half of the density proof in
Getz–Hahn, *An Introduction to Automorphic Representations*
(`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`),
Proposition 4.4.7 and its proof, printed pp. 116–118 (PDF pp. 131–133).
There a vector is convolved with \(f(g) = \int_K f_0(k) f_1(k^{-1}g)\,dk\),
where \(f_0\) is a matrix coefficient of a finite-dimensional
representation of \(K\) concentrated near \(1\) and \(f_1\) is a smooth
bump; the translates of \(f_0\) span a finite-dimensional space, which
makes \(\pi(f)\varphi\) a \(K\)-finite vector. The Lean proof starts from
a vector that is already smooth, so the bump \(f_1\) is not needed: it
averages over the compact group \(C\) against weights whose left
translates span a finite-dimensional complex vector space (the set
\(S\) above), which play the role of \(f_0\), and it approximates in the
topology of all Lie word derivatives rather than in the topology of the
representation space.

Equation (6.24) of the same book, printed p. 170 (PDF p. 184), defines
\(K\)-finite vectors for \(K = K_\infty K^\infty\), with \(K_\infty\) a
maximal compact subgroup of \(G(F_\infty)\) and \(K^\infty\) a compact
open subgroup of the finite adelic points, as the vectors whose
\(K\)-orbit spans a finite-dimensional space. On the finite factor this
is the same as invariance under an open subgroup. If the
\(K^\infty\)-orbit of a vector spans a finite-dimensional space \(W\),
the action on \(W\) is a continuous homomorphism from the compact totally
disconnected group \(K^\infty\) to the connected Lie group
\(\mathrm{GL}(W)\); by Lemma 5.3.10, printed p. 142 (PDF p. 157), its
kernel is a closed normal subgroup of finite index, hence an open
subgroup fixing the vector. Conversely, if an open subgroup \(L\) fixes
the vector, then \(L \cap K^\infty\) is open in the compact group
\(K^\infty\) and so has finite index, and the \(K^\infty\)-orbit is
finite. `IsCanonicalL2FiniteVector` uses this level formulation: its
first clause asks for a finite-dimensional orbit span under the
archimedean pullback \(\{k \in G(F_\infty) : \iota_\infty(k) \in K\}\) of
the given compact adelic subgroup \(K\), and its second clause asks for
some open subgroup of the finite adelic points fixing the vector. In
the theorem proved here that open subgroup is the prescribed \(L\),
supplied explicitly.

The preservation of the closed invariant subspace and of the level
\(L\) is not part of the cited proposition; it follows from the
commutation of the archimedean and finite factors and the properties of
the Bochner integral used above.
