# Proof of the Levi product comparison from one GL transfer

`leviProduct` proves `LeviProductStatement`. The proof uses the fixed
extensions of the operator system throughout. It first separates the GL
factor without knowing the residual scalar.

Write $c_j$ for the support class of occurrence $j$, $a_j$ for its Arthur
weight, and $d$ for the residual component index. Admissibility,
irreducibility and the signed action of the lifts allow `leviSigned` to
compare the given extension on each inducing space with the signed GL
operator tensored with the identity. Call the resulting scalar $z_c$.
Left multiplication by $(1,\epsilon)$ changes the second tensor factor
to $\pi_c(\epsilon)$, by `shift`. The tensor trace formula and translation
of the second test give `factor` for all $f,h$,

$$
  T(f,h)=\Theta_{\mathrm{GL},w}(f)\,W_z(h),\qquad
  W_z(h)=d^{-1}\sum_j a_j z_{c_j}\Theta_{c_j}(h).
$$

Here $T$ is `LeviFactors.trace`, $\Theta_{\mathrm{GL},w}$ is
`LeviFactors.glTrace` and $W_z$ is the public definition `weighted`. The
public theorem `factor` states this identity for an arbitrary family of
scalars $z$ satisfying `ScalarAt` and an arbitrary residual shift
$\epsilon$; it uses no matching data, so it is available apart from the
rest of the proof, for instance where only the factorization, and not
the determinant compatibility, is needed.

Evaluate this equality at the nonzero GL transfer in `Matching`.
On supported tests, cancel the GL value in the full normalization.
`TensorRelation.apply` identifies the remaining sum with the residual
distribution at $s$, using ECR2 when the sum has length one. On the
complementary component the match with zero, written as an empty sum,
gives $W_z(h)=0$. The determinant permutation makes the residual
distribution vanish there as well, since $s$ and $s+s_{\rm Arthur}$ have
the same determinant. Splitting the residual characters over the two
components gives agreement on all tests. In the other group types all
tests already satisfy the support condition.

For determinant compatibility, `recover` separates the residual
characters. The pairing is constant on each fibre of the label map, so
`weight_ne` permits division by its summed Arthur weight. Thus $z_{c_j}$
is the pairing of $j$ with $s$. The permutation of the packet multiplies
this scalar by the parity character of $\det s$. To realize the label
permutation on representation spaces, `twist_equiv` uses the actual
determinant twist in `Tempered.residualSpectrum`. Independence and
componentwise character equality identify its action on classes with
the prescribed twist. Regularity of Haar measure follows from second
countability. The residual intertwiner contributes the same parity
character at $\epsilon$. Evaluating on pure tensors proves commutation
with the shifted extension.

Finally, for each supported $h$, keep the same residual matching sum.
Cancellation at the chosen GL test identifies its value with $W_z(h)$,
so `factor` supplies the identity for every GL test. This proves the
product assertion without assuming multiplicativity or using an
intertwining relation for the induced representation.
