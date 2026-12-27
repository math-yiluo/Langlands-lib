# Change of variables for the weighted unit terms

`Langlands.Stabilization.MWWeightedTransportStatement` constructs
`Input.WeightedTransport` from quotient integrals. The application is
Arthur, *A stable trace formula I. General expansions*, §8, (8.1) and
the following remark, p. 105 (`arthur-stable-trace-formula-I`). The
analytic model comes from Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.2, pp. 185–186, and II.4.1–2,
pp. 300–303 (`moeglin-waldspurger-2016-twisted-stabilization-1`),
in the ordinary case with trivial twisting character. The transport
in the proof of II.4.2(3) uses an adjusted conjugator in good position.
Here the conjugator and the transport data before integration are given.
The intended comparison is the ordinary specialization of vol. 2,
VI.5.2(1) and VI.5.5, pp. 694 and 697, with the good-position choices
of VI.2.2, pp. 624–625
(`moeglin-waldspurger-2016-twisted-stabilization-2`).

## One integral

A `WeightedOrbital.Row` on a group \(G\) gives an element \(\gamma\),
a subgroup \(H\) centralizing it, a measurable structure and measure
\(\mu\) on \(H\backslash G\), a nonnegative real number \(D\), and
a real function \(v\) on the quotient. Its value is
\[
 \sqrt D\int_{H\backslash G} f(x^{-1}\gamma x)\,v(Hx)\,d\mu(Hx).
\]
In the integral case on p. 186, these coordinates are to represent
the centralizer in the Levi, the quotient measure, the discriminant
and the weight. The argument needs only centralization for the orbit
map to be well defined.

For a group automorphism \(a\), `Row.Transport` requires the second
element to be \(a(\gamma)\), equal discriminants and a measure-preserving
measurable equivalence taking \(Hx\) to \(H'a(x)\) and preserving the
weight. It contains no equation between values of integrals. The
transport of the quotient measure is a separate input even when the
ambient Haar measure is fixed.

## Limits and unit tests

An `IntegralFamily` is a pair of finite sums of such rows for each
parameter, with common indices and complex coefficients and with the
above transport on every row. A nontrivial filter specifies the limit.
This allows a single integral as a constant family and models the
finite sums followed by a limit in II.1.2(2). `Evaluates` requires
integrability of every term on the given test and convergence of the
sums to the prescribed value. The function `functional` uses `limUnder`
on all functions. The assertion on arbitrary functions uses the total
Lean conventions for integrals and `limUnder`. It implies neither
convergence nor linearity outside the given domain.

`Input.IntegralTransport` has the same ambient and auxiliary unit
conditions, class bijections \(\tau_r\) from the second expansion to
the first, and factor equations as `WeightedTransport`. For each pair
\(r\) and each second class index \(k\) it supplies an `IntegralFamily`.
The group is the product of the indicated local rational point groups
over the added finite places. The automorphism acts there by the
specified adjoint points. On the products of the first and second
normalized unit tests respectively, the two sums must evaluate in the
limit to \(w_r(\tau_r k)\) and \(w'_r(k)\) of the two expansions.

The conclusion retains the unit data and the bijections and identifies
both functions \(J,J'\) with these limit functions on products of tests.
`HEq` allows the domain types to depend on the unit data. In particular
the required pullback equation holds for every tuple \(f\),
\[
 J'_r(k,f)=J_r(\tau_r k,(f_v\circ a_v)_v).
\]
Realizing the quotient measures, weights, discriminants, class indices,
transfer factors and limiting expressions for the arithmetic groups is
external to this implication. No assertion of the weighted fundamental
lemma is used in the change of variables.
