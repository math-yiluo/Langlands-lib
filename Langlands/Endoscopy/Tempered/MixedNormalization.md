# Recovering the shifted action by joint normalization

`Langlands.Endoscopy.Tempered.mixedNormalization` proves
[MixedNormalizationStatement](MixedNormalizationStatement.md). The argument
adapts the product test comparison of [AGIKMS](https://arxiv.org/abs/2410.13504v3),
§6.3, pp. 106–107, to the whole GL product in the setting of Appendix D.2.
It uses the paired extension convention of §1.10. The matching and
normalization hypotheses and the two alternatives for the even orthogonal
case are explicit in the statement.

## Scalar comparison

Let $c$ be a residual support class. The external tensor product is irreducible
by irreducibility of the individual factors and admissible Schur on the GL
factors. Write $\rho_c$ for the residual model. The prescribed Levi action
makes $F_c=U\otimes\rho_c(\varepsilon)$ intertwine the same actions as the
actual extension $T_c$. Schur applied to $F_c^{-1}T_c$ gives $T_c=z_cF_c$.
The product trace formula and the inverse left translation on the residual
factor give the full Levi trace as $\Phi(f)$ times

$$
 W_z(h)=d^{-1}\sum_j \langle s_{\mathrm{Arthur}},j\rangle
 z_{c_j}\Theta_j(h).
$$

Here $d$ is the index used in the residual distribution, and the sum keeps
all occurrences. Use the one detecting GL transfer pair and the joint
normalization. For the residual sum of length one apply ECR2 on the smaller
tempered group. For every other length use the given tensor relation.
Cancellation of the nonzero $\Phi(f)$ now identifies $W_z$ with the residual
distribution on supported tests.

## Recovering the individual signs

If all $|z_c|\leq 1$, apply the scalar part of
[SupportedPowersStatement](SupportedPowersStatement.md). The reference
packet has the required determinant action by `ResidualComponent`. Pairings
agree within each fibre, so the component average determines each sign.

The period hypothesis implies precisely the bound needed here. If $m>0$
is a period of $\theta$, then $U^m$ commutes with the GL representation.
Schur makes it scalar, and the nonzero fixed functional forces that scalar
to be one. Since $\varepsilon^2=1$, evaluation on pure tensors gives
$F_c^{2m}=1$. For any positive period $n$ of $T_c$, comparing the two
operators at exponent $2mn$ gives $z_c^{2mn}=1$ on a nonzero space.

If the bound fails, the support condition is vacuous outside the even
orthogonal case. In that case the complementary match applies. The empty
sum on the target gives $W_z=0$ on the other component. The determinant
permutation also forces the reference distribution to vanish there. Split
an arbitrary test into its two components and add the identities. Now
`PairedExtension.recover` isolates a class by full character separation.
Since $s_{\mathrm{Arthur}}=0$, the weight of the fibre of each occurrence
is its positive cardinality. In both cases the result is
$z_{c_j}=\langle s,j\rangle$.

## Transport and unrestricted trace

For an even orthogonal residual group, `residualSpectrum` constructs the
twist by the actual determinant character. Splitting tests and comparing
characters on each component identifies the twisted partner by independence.
The resulting linear equivalence $e$ intertwines the two residual models up
to the component character. At $\varepsilon$ this character is the parity
of $\det s$, exactly the ratio prescribed by the packet permutation for the
two recovered signs. Thus $1\otimes e$ commutes with the shifted extensions
between the two inducing spaces. Finally substitute the recovered signs in
$W_z$ and use multiplicativity of the pairing. This gives the product formula
for all GL and residual tests as well as the equality of operators.
