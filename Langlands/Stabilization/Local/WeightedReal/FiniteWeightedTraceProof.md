# Finite range and the weighted trace

`finiteWeightedTrace` proves `FiniteWeightedTraceStatement` of
`Langlands.Stabilization.Local.WeightedReal.FiniteWeightedTrace`. The weight
acts after the integrated twisted operator, as in Waldspurger, *La formule des
traces locale tordue*, arXiv:1205.1100v2, §2.7, where the weighted character is
the trace of \(\mathcal M_{\tilde M}^{\tilde G}(\pi)\,
\operatorname{Ind}_{\tilde P}^{\tilde G}(\tilde\pi,f)\). In the chart
\(g\mapsto g\delta\) one has \(\tilde\pi(g\delta)=\pi(g)\tilde\pi(\delta)\), so
the integrated twisted operator is \(U(f)=I(f)B\). Here
\(I(f)x=\int_G f(g)\pi(g)x\,d\mu(g)\) is `integratedManifoldTestAction` and
\(B=\tilde\pi(\delta)\) is `π.op δ`. The private definition `integrate_twist`
records \(f\mapsto I(f)B\) as a complex linear map on the tests \(T\).

## Admissibility and finite range

`finite_range` proves that for \(f\in T\) (the submodule `compactFiniteTests`
for the left translations \(g\mapsto k^{-1}g\), \(k\in K\)) the operator
\(U(f)\) has finite rank and takes values in the \(K\)-finite vectors \(F\).

Membership of \(f\) in \(T\) gives a finitely generated space of functions on
\(G\) containing every translate \(g\mapsto f(k^{-1}g)\). The span \(S\) of
these translates (`leftTranslateSpan`) is therefore finite dimensional. It
consists of smooth compactly supported tests, since each translate is the test
`leftTranslateManifoldTest`. The group \(K\) acts on \(S\) by left
translation (`leftTranslateRep`), every linear coordinate of an orbit is
continuous in \(k\) because \(f\) is continuous with compact support
(`continuous_leftTranslateRep`), and \(f\) is a finite vector for this action
because \(S\) is finite dimensional.

For each \(x\) in the Hilbert space \(V\), the map
\[
  e_x:S\to V,\qquad \varphi\longmapsto I(\varphi)Bx,
\]
intertwines left translation with the restriction of \(\pi\) to \(K\), because
\(I(\lambda(k)\varphi)=\pi(k)I(\varphi)\)
(`integratedManifoldTestAction_leftTranslate`). Hence \(U(f)x=e_x(f)\) is the
image of a finite vector under an intertwining map, so it is \(K\)-finite.
This gives the inclusion of the range of \(U(f)\) in \(F\).

Finite rank needs a bound uniform in \(x\), and this is where admissibility is
used. `IsAdmissibleLC π K` states that for every continuous matrix
representation \(\tau\) of \(K\) the space of \(K\)-intertwiners from \(\tau\)
into \(\pi\) is finite dimensional; by definition this is the hypothesis
`IsAdmissibleGKModule` for the restriction of \(\pi\) to \(K\).
`finiteDimensional_span_range_of_compactCoordinates`, applied to the whole
family \((e_x)_{x\in V}\) and the finite vector \(f\), concludes that the
values \(e_x(f)\), \(x\in V\), span a finite dimensional space: each \(e_x\)
restricted to the orbit space of \(f\) is an intertwiner from one fixed matrix
representation, and these intertwiners lie in one finite dimensional space.
This span contains the range of \(U(f)\), so \(U(f)\) has finite rank.

## Restriction of the weight to the finite range

Let \(W:F\to V\) be any complex linear map. `weight_operator` restricts \(W\)
to the finite dimensional space \(\operatorname{im}U(f)\subseteq F\). A linear
map on a finite dimensional normed space is continuous, so this restriction is
a bounded operator \(D\). Composing \(D\) with the corestriction of \(U(f)\)
to its range gives a bounded operator \(L(f)\) on \(V\) with
\(L(f)x=W(U(f)x)\). Its range lies in the finite dimensional image of \(D\), so
\(L(f)\) is trace class by `isTraceClass_of_finiteDimensional_range`. Hence
`HasFiniteWeightedTrace F W (U f) (tr L(f))` holds. Only the restriction of
\(W\) to a finite dimensional subspace is used, so no continuity of \(W\) on
\(F\) is needed.

## Linearity

`trace_form` makes \(f\mapsto\operatorname{tr}L(f)\) a linear form. The
operator \(L(f)\) is determined by its pointwise formula. Since \(U\) is
linear in \(f\) and \(W\) is linear, the formula gives
\(L(f+g)=L(f)+L(g)\) and \(L(cf)=cL(f)\). The operator trace is additive and
homogeneous on trace class operators (`operatorTrace_add`,
`operatorTrace_smul`), so \(J(f)=\operatorname{tr}L(f)\) is complex linear on
\(T\).

## Uniqueness

`HasFiniteWeightedTrace.unique` proves that the value of a finite weighted
trace is unique: two operators representing \(x\mapsto W(U x)\) agree at every
vector, so they are equal and have the same trace. Any linear form \(J'\) with
`HasFiniteWeightedTrace F W (U f) (J' f)` for all \(f\) therefore agrees with
\(J\) at every test. Uniqueness uses only this trace condition, not the
comparison below.

## Comparison with the twisted trace

`compare_trace` treats the case where \(W\) is the inclusion of \(F\), so that
\(L(f)x=U(f)x\). `OmegaRepresentation.HasTrace δ μ φ c` is
`HasTwistedTraceOn` for the top subgroup of \(G\), with the pullback of \(\mu\)
along its inclusion into \(G\) and the function \(g\mapsto\varphi(g\delta)\).
Under the hypothesis \(\varphi(g\delta)=f(g)\) its integrand at \(x\) is
\(h\mapsto f(h)\pi(h)Bx\). On \(G\) this integrand is continuous with compact
support, hence integrable. The inclusion of the top subgroup is a measurable
embedding with full range, so pushing the pulled back measure forward recovers
\(\mu\). Change of variables (`MeasurableEmbedding.integrable_map_iff` and
`MeasurableEmbedding.integral_map`) gives integrability on the top subgroup and
identifies the integral there with
\(\int_G f(g)\pi(g)Bx\,d\mu(g)=U(f)x=L(f)x\). Thus `HasTrace` holds with the
trace class operator \(L(f)\) and the value \(J(f)\), with the same
normalization of the measure.

## Assembly

`finiteWeightedTrace` takes the finite range and \(K\)-finiteness from
`finite_range`. For each weight \(W\) it takes \(J\) from `trace_form`, the
comparison from `compare_trace` and uniqueness from
`HasFiniteWeightedTrace.unique`.
