# Recovering the χ-data comparison from a single section

Let \(d\) be nonsquare in a number field \(K\) and at a nonempty finite
family of distinct real places \(r_i\). Fix a Hecke character \(\xi\) of
\(L=K(\sqrt d)\) and assume that every oriented component \(\xi_i\) at
these places satisfies `IsChi`. Thus its restriction to real scalars is
the quadratic norm sign. The results are conditional on this hypothesis
and do not construct a global character with prescribed local components.

Write \(C\) for `quadraticComplement`, \(h(x)=x/\bar x\), and \(h_i(x)\)
for the real images of \(h(x)\). The continuous character `quadraticTorus`
is \(\tau_i=\xi_i^{-1}|_{L_i^1}\) on the norm-one torus. The two key
identities are
\[
 \xi_i(y)^2\tau_i(y/\bar y)=1,\qquad
 C(x)^2=\prod_i\tau_i(h_i(x)).
\]
The first is `quadraticTorus_parameter` by `IsChi.comparison_iff`.
The second is `quadraticComplement_sq` by `quadraticComplement_eq`,
the first identity and compatibility of the Hilbert map with base change.
Continuity follows from `smoothQuadraticReal` and `torus_val_continuous`.

## A single section determines all the characters

Fix any finite set \(S\) of finite places of \(K\), a tuple \(w\) of local
norm-one points there and a neighbourhood \(W\) of its coordinates. Use
the samples \(v\) of `globalSamples` from regular global norm-one points
whose finite coordinates lie in \(W\). Choose one \(X(v)\in L^\times\)
for each sample with \(h_i(X(v))=v_i\). For continuous local torus
characters \(\theta_i\), `quadraticChi_comparison_iff` proves
\[
 \left(\forall v,\ C(X(v))^2=\prod_i\theta_i(v_i)\right)
 \quad\Longleftrightarrow\quad
 \theta=\tau .
\]
By `dense_globalSamples_of_local`, the two continuous products agree on
the whole real product if they agree on these samples. Setting every
coordinate except one equal to the identity recovers each factor.

`quadraticChi_no_unsquared_section` rules out the same equality with
\(C(X(v))\) in place of its square, even for one choice of the section.
Squaring would give \(\theta_i^2=\tau_i\). But \(-1\) in each local torus
has square one, whereas `quadraticTorus_minusOne` gives \(\tau_i(-1)=-1\)
by the real norm sign.

## Changing lifts

For any fixed \(x\in L^\times\), multiply \(x\) by scalars \(a\in K^\times\)
constrained to a neighbourhood of one at any finite set \(T\) of finite
places of \(K\). `quadraticChi_values` gives the exact set of values
\(\{C(x),-C(x)\}\). Indeed their squares agree, and
`quadraticComplement_window_iff` together with the nontrivial real sign
supplies a scalar with complementary value \(-1\). Consequently even an
arbitrary function of the real Hilbert images cannot recover \(C\) on
this constrained fibre (`quadraticChi_no_unsquared`).
