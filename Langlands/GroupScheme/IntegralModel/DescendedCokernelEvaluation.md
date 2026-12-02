# Evaluating special-fibre cokernel maps on integral representatives

This file contains three evaluation rules that are used when the cokernel
of a comparison of special fibres is a group defined over a smaller
residue field.

Let \(q:G\to Q\) be a homomorphism of affine groups over a field \(k\),
let \(L/k\) be a field extension and \(\beta\) a \(k\)-automorphism of
\(L\). In `Lie.baseChangeGaloisEquiv_target`, the differential of \(q_L\)
commutes with the \(\beta\)-semilinear coefficient actions on the Lie
algebras of \(G_L\) and \(Q_L\). The proof reads both sides through
`Lie.kernelBaseChangeLinearEquiv`, which identifies the Lie algebra of the
extended group with the dual-number kernel of the original group with
coefficients in \(L\). There the differential is composition with \(q\),
and the coefficient action is the map of dual numbers induced by
\(\beta\). The two commute (`lieKernelTargetLinear_map`).

Let \(R\) be a local domain with
fraction field \(K\) and residue field \(k\), and let \(f:N\to M\) be a
homomorphism of smooth integral models of a \(K\)-group over the generic
identity, with \(\mathfrak m\,\operatorname{Lie}M\subset
\operatorname{Lie}N\). Let \(q:\overline M\to Q\) be a homomorphism of
\(k\)-groups whose differential is surjective with kernel the image of
the differential of \(\bar f\). Then
\[
\operatorname{Lie}M/\operatorname{Lie}N\;\cong\;\operatorname{Lie}Q
\]
as \(R\)-modules. The equivalence `lieLatticeQuotientEquivCokernelLie` is
`lieLatticeQuotientEquivSpecialFibreCokernel`, which identifies the
lattice quotient with the cokernel of the differential of \(\bar f\),
followed by the first isomorphism theorem for the differential of \(q\).
`lieLatticeQuotientEquivCokernelLie_mk` evaluates the class of an integral
Lie vector \(X\) by applying the differential of \(q\) to its reduction.

For composable homomorphisms \(i,q\) of affine groups over a field,
`genericLie_map_equiv_comp` uses `GenericLie.equiv` to identify the
differential of \(q \circ i\) with the composite of the two target maps
`Lie.targetMapLinear` on dual-number kernels.

These rules are internal to the Library. They prepare the comparison of
the quotients \(T(K)_r/T(K)_s\) and \(\mathfrak t(K)_r/\mathfrak t(K)_s\)
with the points and the Lie algebra of a special-fibre cokernel in
Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Proposition B.10.17, printed p. 695.
