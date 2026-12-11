# Traces on closed invariant subspaces and quotients

Module: `Langlands.Representation.RealReductive.TraceSubquotient`, namespace
`Langlands.RealReductive`.

This internal module proves the first assertion of
`Langlands.RealReductive.TraceAdditivityStatement`, in a form that needs no structure of a
real reductive group. `G` is any topological group, `H` a subgroup with a measure `μ`, and
`f : G → ℂ` a function. `HasTraceOn π H μ f c` (from `IntegratedOperator`) says that the
vectorwise integral `x ↦ ∫_H f(h) π(h) x dμ(h)` is a trace-class operator with trace `c`.
The argument is elementary operator theory. Trace-class operators and their traces are recalled
in Knapp, *Representation Theory of Semisimple Groups* (1986), Chapter X, §1, printed p. 333
(PDF p. 347). With respect to a closed invariant subspace and its
orthogonal complement, the integrated operator is block triangular. Its diagonal blocks are
the integrated operators of the subspace and of the quotient.

## Main results

- `hasTraceOn_of_conj π H μ f a A hA hint e he`: let `A` on a Hilbert space `E` be trace
  class and equal to the vectorwise integral of `f(h) a(h)` over `H`. If a bounded linear
  isomorphism `e : E → F` satisfies `π(h) ∘ e = e ∘ a(h)` for `h ∈ H`, then
  `HasTraceOn π H μ f (tr A)`. The integrated operator of `π` is `e A e⁻¹`. It is trace
  class with the trace of `A` by `operatorTraceCyclicity` (`OperatorTraceProof`), and the
  integral commutes with the bounded map `e`.
- `hasTraceOn_of_continuousLinearEquiv σ π H μ f c e he hc`: traces are transported along a
  bounded linear isomorphism intertwining two representations.
- `hasTraceOn_subquotient W V Q H μ f i q hi hq hinj hsurj hex c hc`: let
  `i : W → V` and `q : V → Q` be bounded intertwiners of Hilbert representations, with `i`
  injective, `q` surjective, and `range i = ker q`. If `HasTraceOn V.action H μ f c`, then
  there are `a`, `b` with `HasTraceOn W.action H μ f a`, `HasTraceOn Q.action H μ f b` and
  `c = a + b`. No admissibility is needed.

## Proof of `hasTraceOn_subquotient`

Let `T` be the integrated operator of `V` and `S = ker q`, a closed `G`-invariant subspace.
`operatorTrace_orthogonalCompression_add` (`OperatorTraceOrthogonalCompression`) shows that
the compressions `P_S T P_S` and `P_{S^⊥} T P_{S^⊥}` are trace class, with traces adding up
to `tr T`. Both compressions are again integrated operators, of the compressed integrands
(`orthogonalCompression_apply_integral`).

- The subspace. `i` corestricts to a bounded bijection `W → S`, whose inverse `e` is a
  bounded linear isomorphism `S ≅ W` (open mapping theorem,
  `ContinuousLinearEquiv.ofBijective`). Since `S` is invariant, the compression of `V.action h`
  to `S` is its restriction, and `e` intertwines it with `W.action h`.
  `hasTraceOn_of_conj` gives the trace of `W`.
- The quotient. `q` restricted to `S^⊥` is a bounded bijection onto `Q`: injective since
  `S ∩ S^⊥ = 0`, surjective since `q y = q(P_{S^⊥} y)`. The same identity shows that this
  isomorphism intertwines the compression of `V.action h` to `S^⊥` with `Q.action h`.
  `hasTraceOn_of_conj` gives the trace of `Q`.
