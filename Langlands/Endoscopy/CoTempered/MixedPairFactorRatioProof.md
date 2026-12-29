# The mixed pair comparison from the row factor identity

`mixedPairFactorRatio` proves `MixedPairFactorRatioStatement` by applying
the reduction `mixedPairFactorRatioOfRow` to `rowFactorRatio`. The comparison
implements the scalar step of the change of normalization in Proposition 4.5.2
of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§4.5, p. 96 (TeX lines 6965–6987). The reduction concerns the scalar
identity on a punctured neighborhood of zero. It does not evaluate an
intertwining operator at zero or establish the sign of its normalization.

Write $\phi_C$ for `associatedArtinRep C`, $A=X_k$,
$B=\operatorname{diagonalA}(A)$, $B'=\operatorname{swapRep}(A)$ and
$Y_i=\operatorname{swapRep}(X_{k.\mathrm{succAbove}(i)})$. The two varying
parameters $B$ and $B'$ have identical `artinLambda` because both insert the norm diagonal
in the two copies of $\mathrm{SL}_2$. Write $M$ for `monodromyFactor`.
The parameter side of the row identity is
$$
\prod_i
\frac{M(\phi_{Y_i}^{\vee}\otimes\phi_{B'},z)}
     {M(\phi_{Y_i}^{\vee}\otimes\phi_B,z)}.
$$

Let $c$ be conjugation by the chosen lift on the Weil group, or the identity
when the lift is absent. Fix $i$ and put $\phi=\phi_{Y_i}$. Parity of
$X_{k.\mathrm{succAbove}(i)}$ gives conjugate self-duality, which passes to
the swapped block and to $\phi$. Write $D(g)=(g^{-1})^{\mathsf T}$. The
intertwining matrix $J$ satisfies $J\phi(x)=D(\phi(cx))J$. Applying the
involutive automorphism $D$ gives
$$
D(J)\phi^\vee(x)=\phi(cx)D(J).
$$
Here $c$ acts trivially on the Deligne factor. The Artin norm is invariant
under $c$, so `associatedArtinRep_conjugateA` identifies $\phi(cx)$ with
$\phi_{{}^cY_i}(x)$ in the quadratic case. Thus `dual_tensor` applies
`monodromyFactor_congr` with $D(J)\otimes 1$ to replace $\phi^\vee$ by
$\phi_{{}^cY_i}$ in either monodromy factor.

Write $\gamma(U,V)$ for `MixedCross.gamma` at $(\psi,\mu,z)$. To compare
with the transition, `crossFactor_eq_div` takes inverses. By
`MixedCross.ratio_eq_inv` and `MixedCross.gamma_div`,
$$
\left(\frac{\gamma(Y_i,{}^cB')}{\gamma(Y_i,{}^cB)}\right)^{-1}
=\frac{\gamma({}^cY_i,B)}{\gamma({}^cY_i,B')}
=\frac{M(\phi^\vee\otimes\phi_B,z)}{M(\phi^\vee\otimes\phi_{B'},z)}.
$$
The common infinitesimal parameter gives equal underlying Weil
representations after tensoring with $\phi_{{}^cY_i}$. Their common nonzero
Weil epsilon value cancels, leaving the determinant correction and the
Euler terms in $M$. Inversion is injective even at zero under Lean's
convention $0^{-1}=0$.

`MixedSign.normalizer_div_normalizer` expresses the diagonal normalizer
divided by the swapped normalizer as the product of the cross factors.
`Fin.univ_succAbove` writes the full index set as $k$ inserted into the
image of `k.succAbove`. Erasing $k$ and applying `Finset.prod_map` gives
exactly the product displayed above, with $B'$ in the numerator.

On the representation side, `thetaBlocks` reverses the two blocks and pulls
each back by the pinned twist. `twistEquiv` transports the equivalence in
`HasParameter` to each pullback, preserving its parameter. These equivalences
with irreducible admissible objects also supply the hypotheses of
`inversionPairFactorsExistence` for the target pair. This produces $L',e'$
for the pullbacks of `hat` and `tgt₀` while retaining the given $L,e$ for
the pullbacks of `hat` and `low`. The unique inversion is
$(0,1)$, so it pairs the varying row with the contragredient of the fixed row.
Applying the row identity for $(\psi_W,\nu)$ gives the displayed product
on a punctured neighborhood of zero. The row identity already incorporates
the analogous cancellation for this character and measure. Thus the two
calculations agree through $M$ without identifying $\psi_W$ with $\psi$
or $\nu$ with $\mu$.

At $(z,0)$ the single inversion contributes the arguments $z-0$ and
$1+z-0$. Hence `normalizingNumerator` and `normalizingDenominator`
give the numerator $N$ and denominator $D$ of `rowNormalizer` for $L,e$,
and similarly $N',D'$ for $L',e'$. Rewriting
$(N/D)/(N'/D')=(ND')/(DN')$ yields the diagonal normalizer divided by
the swapped normalizer on the same punctured neighborhood.
