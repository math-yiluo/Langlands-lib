# Proof of the identity twist comparison

`identityComparison` proves `IdentityComparisonStatement` of
`Langlands.Stabilization.Local.WeightedReal.IdentityComparison`; the statement
page explains the two prescriptions being compared and their sources. The
notation is that of the statement. Given a parabolic pair \(P\), unitary
admissible finite length data \(\sigma\) on the zero Levi and an exponent
\(\nu\), `inducedWeightedTrace` gives `HasRegularWeightedTraces` for the
normalized induction \(\pi=\operatorname{Ind}_P^G(\sigma,\nu)\), for every
twisted space of \(G\) on a fixed type, here \(G\) itself, every character,
twisted action, base point and Haar measure. The private theorem `compare_traces`
derives `HasIdentityComparison` from `HasRegularWeightedTraces` for any
Hilbert representation \(\pi\); `identityComparison` applies it to the
normalized induction. The rest of this page describes `compare_traces`.

## The identity twist

Take the twisted space `TwistedSpace.ofAut (MulEquiv.refl G)`: the group
\(G\) acting on itself by left and right multiplication. The private
definition `identityTwist` is the twisted action with trivial character and
operators \(\tau(g)=\pi(g)\). Each \(\pi(g)\) is invertible because \(g\) is
a unit and \(\pi\) is a monoid homomorphism. The two covariance laws
\[
  \tau(g\delta)=\pi(g)\,\tau(\delta),\qquad
  \tau(\delta g)=1\cdot\tau(\delta)\,\pi(g)
\]
are the multiplicativity \(\pi(gh)=\pi(g)\pi(h)\). This \(\tau\) is the
witness of `HasIdentityComparison`, and \(\tau(g)=\pi(g)\) holds by
definition. Since \(\pi(1)=1\), also \(\tau(1)=1\).

## The trace construction at the base point

Fix a left Haar measure \(\mu\). `HasRegularWeightedTraces`, applied to this
twisted space, the trivial character, \(\tau\), the base point \(1\) and
\(\mu\), gives the semisimplicity of the compact finite vectors, the block
family \(p_i\) with ranges \(H_i\) and the continuous maps \(\ell_i\)
extending the projections. These are the first witnesses of
`HasIdentityComparison`. The test action there is
\[
  U(f)y=\int_G f(g)\,\pi(g)\tau(1)y\,d\mu(g).
\]

Now fix the root data \(\Phi,a\), the subset \(D\subseteq\Phi\), the factors
\(r,s\), the regular point \(x\) and, on each compact type, the unitary maps
\(N_i\) with their rank-one transitions and analyticity. Put
\(J_i\) = `forward a D r (N i) x` and \(J'_i\) = `backward a D s (N i) x`.
For each \(i\), `pairedNormalization` gives three facts:

* \((J_i,J'_i)\) satisfies `RegularWeight.RegularData`;
* the chamber of \((J_i,J'_i)\) is the ordinary block
  \(C_i\) = `regularBlock a D r s (N i) x 1 1`;
* the weight \(M_i\) of \((J_i,J'_i)\) is \(W_i\) = `limitOp Φ a (C i)`.

The second fact turns the hypothesis `HasRayValues` for the \(C_i\) into
the ray hypothesis of `HasRegularWeightedTraces` for the chambers of
\((J_i,J'_i)\). The trace construction then gives continuous linear maps
\(A\) and \(L\) on the test space with
\(\ell_iA(f)y=M_i\ell_iU(f)y\), \(A(f)\) trace class,
\(L(f)=\operatorname{tr}A(f)\), the compact type expansion
\[
  \sum_i\operatorname{tr}_{H_i}\bigl(M_i\,\ell_iU(f)|_{H_i}\bigr)=L(f)
\]
as a `HasSum`, finite rank of \(A(f)\) on left compact-finite tests, and
uniqueness of \(L\) among continuous linear forms that agree with it on
these tests. \(A\) and \(L\) are the witnesses of the conclusion.

The operator of the conclusion is \(U_1(f)\), integration against
\(1\cdot\mu=\mu\), so \(U_1(f)\tau(1)y=U(f)y\) and the component equations
\(\ell_iA(f)y=M_i\ell_iU_1(f)\tau(1)y\) are those of the construction.
Trace class, the trace identity and finite rank are taken over unchanged.

## Comparison of the summands and the scaling

Let \(c\ge 0\) and let \(B(f)\) be the integrated operator for \(\mu\)
composed with \(\tau(1)\), that is \(B(f)=U(f)\). The Bochner integral
against \(c\mu\) is \(c\) times the integral against \(\mu\) (Mathlib's
`integral_smul_nnreal_measure`), and \(\tau(1)=1\), so
\(U_c(f)=c\,B(f)\). Compressing to \(H_i\) by \(\ell_i\), composing with a
weight and taking the trace are complex linear; the private lemma
`weighted_smul` records
\[
  \operatorname{tr}_{H_i}\bigl(M\,\ell_i(cB)|_{H_i}\bigr)
  =c\,\operatorname{tr}_{H_i}\bigl(M\,\ell_iB|_{H_i}\bigr).
\]
With \(W_i=M_i\) from `pairedNormalization`, the ordinary summand
\(\operatorname{tr}_{H_i}(W_i\,\ell_iU_c(f)|_{H_i})\) is therefore \(c\)
times the summand of the compact type expansion for \(\mu\). Multiplying
that convergent sum by the constant \(c\) gives
\[
  \sum_i\operatorname{tr}_{H_i}\bigl(W_i\,\ell_iU_c(f)|_{H_i}\bigr)=c\,L(f)
\]
for every test \(f\), as a `HasSum`.

## Uniqueness of the continuous functional

The private lemma `scale_unique` proves the last clause. Let \(L'\) be a
continuous linear form whose ordinary sums at \(c\) converge to \(L'(f)\)
for every left compact-finite test \(f\). Sums in \(\mathbb C\) are unique,
so \(L'(f)=c\,L(f)\) on these tests. The form \(L'-cL+L\) is continuous and
agrees with \(L\) on the left compact-finite tests, so it equals \(L\) by
the uniqueness clause of the trace construction. Hence \(L'=cL\). The
argument uses no hypothesis on \(c\) and includes \(c=0\), where the sums
and \(L'\) vanish.
