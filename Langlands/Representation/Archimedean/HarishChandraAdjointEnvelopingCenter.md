# Group adjoint invariants in the enveloping center

Let \(G\) be a Hausdorff finite-dimensional real Lie group modeled on a
boundaryless manifold and let \(U=U(\mathfrak g_{\mathbb C})\). Write
\(\iota_{\mathbb R}(Y)=\iota(1\otimes Y)\) for its real Lie generators.
For \(Y\in\mathfrak g\), let \(\gamma_Y\) be the one-parameter subgroup
with initial velocity \(Y\). The theorem
`hasDerivAt_adjointEnveloping_on_oneParameterSubgroup` computes the
derivative at zero of \(t\mapsto \ell(\operatorname{Ad}(\gamma_Y(t))a)\)
for \(a\in U\) and a complex linear functional \(\ell\) on \(U\).
The derivative is \(\ell(\iota_{\mathbb R}(Y)a-a\iota_{\mathbb R}(Y))\).

The proof uses the differential of group conjugation on \(\mathfrak g\)
and the product rule in real Lie algebra coordinates. Elements
satisfying the derivative formula form a complex submodule containing
the identity. To append a real generator on the right, expand its
adjoint orbit in a real basis and use the formula for the preceding
element with each right multiplication composed into \(\ell\). Tensor
product induction extends this step to the complex generators, and
induction in the enveloping degree filtration gives the formula for all
elements.

If \(a\) is fixed by the group, the scalar curves are constant. Linear
functionals separate points of \(U\), so the formula gives commutation
with the real generators, hence with the complex generators and all of
\(U\). This proves `mem_center_of_adjointEnveloping_fixed`. The
construction adapts scalar differentiation from
`Langlands.Global.ArchimedeanEnvelopingInvariantCenter` and uses the
intrinsic one-parameter subgroups from `BoundarylessOneParameterSubgroup`.
The theorem `harishChandraSymmetrizedPolynomial_mem_center` applies
this implication to the adjoint-invariant symmetrization of the
conormal polynomial. `harishChandraCentralOperator` packages that
symmetrization as an element of the center.
