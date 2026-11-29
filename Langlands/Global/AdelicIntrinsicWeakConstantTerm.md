# Weak constant terms of normalized outer Levi restrictions

Let \(P_I\subset P_Q\) be standard parabolics and \(R=P_I\cap M_Q\) the
corresponding intrinsic parabolic of the outer Levi. For an automorphic
function \(f\) on \(U_Q(\mathbb A)M_Q(F)\backslash G(\mathbb A)\), take a
normalized outer Levi slice after translation by a relative split point and
an element of the compact. `intrinsicWeakConstantTerm` identifies the weak
constant term of this slice along \(R\) with the slice of the ambient weak
constant term of \(f\) along \(P_I\), given both weak terms.

The invariance of \(f\) on its parabolic quotient gives invariance under the
outer adelic radical and under the rational points of the inner radical.
The latter lie in the image of the rational points of \(P_Q\), which is
contained in \(U_Q(\mathbb A)M_Q(F)\). The ordinary constant-term comparison
therefore identifies the two ordinary terms after taking the slice.

The slice is a complex linear map, so it transports the ambient finite sum
component by component. The full parameter equivalence for \(R\) preserves
distinct labels and gives the normalized exponent of each transported
component. Directness of the intrinsic exponent sum gives equality of its
unitary part with the unitary part of the given intrinsic decomposition.
The parameter equivalence preserves the condition that the real part is zero,
so this is exactly the slice of the ambient weak term.

`intrinsicWeakConstantTerm_of_nested_decompositions` applies the identity
when \(f\) on the outer quotient is itself an ambient weak term. It uses
transitivity of ambient weak terms, given the inner exponent decomposition
of the ordinary inner constant term of each outer component. This gives the
identity of Delorme's Lemma 3.8(iv) before the final restriction to the inner
Levi, with the additional relative split translation used in the \(J_Q\)
integral of §7. [Patrick Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107, §3.3 and p. 29](https://doi.org/10.1016/j.aim.2023.109107).
