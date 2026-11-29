# Reduction at a place under completion

`exists_place_completion_residueEquiv` compares reduction at a maximal ideal
\(Q\) of the integral closure \(B\) in \(\Omega\) with reduction in a separable
closure \(L\) of a complete nonarchimedean field \(F\). It uses a dense subfield
\(K\) of \(F\) and a \(K\)-embedding of \(\Omega\) into \(L\) with image the
relative separable closure of \(K\). The weak and strict bounds for the spectral
valuation specify that \(B\) maps into the valuation ring and that the
maximal ideal contracts to \(Q\).

The closure of the embedded field is a subfield of \(L\). By density and
continuity of \(F \to L\), it contains \(F\). The compositum equality
`adjoin_separableClosure_of_denseRange` then gives density in \(L\).
For any integer of \(L\), an approximation within distance less than
one is integral and has the same residue. By
`exists_mul_eq_of_valuation_le_one`, that approximation is a fraction
of elements of \(B\) with denominator outside \(Q\). Its residue is
therefore in the image of \(B/Q\). The strict valuation bound identifies
the kernel of reduction, so the induced map on \(B/Q\) is an isomorphism.

On a representative from \(B\), the intertwining identity for the
embeddings gives equivariance for `residueHom`. Since the representatives
surject onto the residue field, trivial action there is equivalent to
trivial action on \(B/Q\). This identifies the inertia kernels.

The proof is the absolute residue comparison corresponding to Serre,
*Local Fields*, I §7, Proposition 20 and II §3, Theorem 1(ii).
