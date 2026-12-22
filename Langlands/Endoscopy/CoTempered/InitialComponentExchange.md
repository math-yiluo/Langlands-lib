# Movement of a constituent on the full orthogonal group

`InitialComponentExchangeStatement` gives two sufficient conditions for
the nontrivial action of Aubert duality on an isolated pair. This is a
derived calculation for the length-one case of AGIKMS, Lemma 7.2.2(2),
p. 123. It uses the signed extension in Appendix B, §B.4, Definition B.4.1,
pp. 162–163, and the rank convention illustrated in §4.4, Example 4.4.1,
pp. 88–89. The two implications apply to any local group with the specified
index-two data.

* In `InitialComponent.OneStep`, `term` is the actual degree of the complex
  on the restriction of a model of $\pi$, extended to the full group with
  the signed action. The first differential `first` must be injective.
  The two terms must have finite length with classes $[\pi]$ and
  $[\pi]+[\tau]$ in the exact Grothendieck group of the **full** group.
  Suppose the assigned sharp model is realized by the signed terminal
  quotient in degree one. Then the label of the dual of $\pi$ is $\tau$.
  This gives movement when the two labels are distinct.
* `InitialComponent.Plane` covers the degree-zero trace with assigned
  rank one. Assume the model computes the signed traces and the raw outer
  trace on every test vanishing on the identity component agrees with the
  character of $\pi$. Suppose a different irreducible $\tau$ has a nonzero
  intertwiner to $\pi$ after restriction. Then the dual of $\pi$ differs
  from $\pi$. The distinct extension hypothesis matters here. No such
  conclusion is asserted for a determinant self-twist.

The degree-one class computation and realization, or the rank and trace
identities for the plane, are hypotheses. The statement does not classify
the inducing data for which they hold.
