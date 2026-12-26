# Removing the apparent spectral poles of the prime sum

`primeExtension` proves `PrimeExtensionStatement` using the triangular
expansion `primeFaceExpansion` and the restriction law `primeFaceWeight`.
The proof uses positive root sets to index the faces.

## The common regular set

The finite list of nonzero vectors in `primeFaceExpansion` gives a dense
set of spectral parameters by avoidance of proper hyperplanes. On this
set all face expansions hold and every prime denominator is nonzero.
The explicit prime sum is continuous at each point of its own domain,
since each restricted value is smooth and each denominator is a product
of linear functions times a constant. In particular an identity with a
smooth function on the common dense set extends to the whole domain of
the prime sum.

## The chamber step

Suppose first that \(P\) is a chamber and every proper subface \(K\)
has a smooth extension \(D_K\) of its prime sum. Write \(W_K\) for the
smooth extension of the quotient \(\theta_P/\theta_P^K\). On the common
regular set the triangular expansion gives
\[
 N=d_P-\sum_{K\subsetneq P}W_K D_K=\theta_P d'_P.
\]
The left side is smooth everywhere. For any proper face \(Q\) of \(P\),
write \(\Lambda_Q\) for orthogonal projection of the parameter to that
face. The restriction law for \(W_K\) and the expansion at \(Q\) give
\[
 d_Q(\Lambda_Q)=\sum_{K\subseteq Q} W_K(\Lambda_Q)D_K(\Lambda).
\]
This identity extends everywhere by continuity of both sides.

Fix a simple root \(v_i\) and take the face \(Q\) on which precisely this
simple root vanishes. If \(\Lambda(v_i)=0\), the projection fixes
\(\Lambda\), so the left side is \(d_P(\Lambda)\). For subfaces \(K\)
of \(P\) outside \(Q\), the factor \(W_K\) vanishes at \(\Lambda\)
because \(i\) does not belong to the vanishing indices of \(K\).
Consequently \(N\) vanishes there. The evaluation forms at the simple
roots are nonzero and their kernels distinct, as witnessed by evaluation
against the Gram dual vectors. `smooth_factor_hyperplanes` gives a smooth
quotient by their product. Incorporating the Gram volume gives smooth
division by \(\theta_P\). The resulting function agrees with \(d'_P\)
on the common dense set and hence on `primeRegular` for \(P\).

## All faces and the limit

Use strong induction on the positive root set, varying the Levi space
and the family. A face becomes a chamber in its own face space, and the
induced family there satisfies the chamber hypotheses by induction. Pull
back the resulting smooth function by restriction of the parameter.
Nested face spaces and restrictions agree, so regular parameters remain
regular and the induced prime sum is the original one. Finally density
gives a nontrivial neighborhood filter within the regular locus at zero.
Continuity of the extension gives the limit there and identifies it with
`comparisonPrime`.
