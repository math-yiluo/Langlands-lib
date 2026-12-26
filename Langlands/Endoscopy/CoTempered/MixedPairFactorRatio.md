# The ratio of the pair factors of `(hat, low)` and `(hat, tgt₀)`

This module states three propositions and proves none of them.

- `MixedPairFactorRatioStatement` compares the Mœglin–Waldspurger normalizing
  factors attached to the reference blocks `(hat, low)` and `(hat, tgt₀)` of the
  twisted operator on `hat × low`.
- `MixedNormalizerRatioSignStatement` says that the scalar `c₀` of
  `MixedPairRenormalizationStatement` is `1` or `-1`.
- `MixedPairRenormalizationReductionStatement` is the implication
  `MixedPairFactorRatioStatement → MixedNormalizerRatioSignStatement →
  MixedPairRenormalizationStatement`. Given the comparison of the factors, the
  change of normalization on `hat × low` is formal. The sign is needed because
  the operator `U'` of the target is a linear equivalence and `U' = c₀ • U`, so
  `c₀` must be nonzero.

## The setting

The hypotheses are those of `MixedPairRenormalizationStatement` up to the rank
equality `h`: the family `X` with distinguished index `k`, the field
automorphism `σ`, the characters `ψ`, `ψW`, the measures `μ`, `ν`, the full
correspondence `c`, and the Arthur rows `hat`, `low` and `tgt₀`. The row `hat`
belongs to the swaps of the `X j` for `j ≠ k`, `low` to `diagonalA (X k)` and
`tgt₀` to `swapRep (X k)`. The value `c₀` and the operators do not occur.

The operator `MixedOperators.IsPairTwistedValue` applies the pinned pullback
first. Its reference blocks therefore lie on the reversed pair shape: they are
the blocks `TwistedGL.thetaBlocks` of `MixedOperators.pairBlocks hat.rep low.rep`,
or of `pairBlocks hat.rep tgt₀.rep`. In order these are `(low ∘ θ, hat ∘ θ)` and
`(tgt₀ ∘ θ, hat ∘ θ)`. The permutation is the transposition `w` of the two blocks.

## The normalizing factors

The only inversion of `w` is the pair `(0, 1)`. For pair factors `L`, `e` (the
L-polynomial `L 0 1` and the ε-monomial `e 0 1` of the first block against the
contragredient of the second), `NormalizedIntertwining.normalizingNumerator`
and `NormalizedIntertwining.normalizingDenominator` at a parameter `s` are

$$
N(s) = L_{01}\bigl(q^{-(1 + s_0 - s_1)}\bigr),\qquad
D(s) = L_{01}\bigl(q^{-(s_0 - s_1)}\bigr)\, c_{01}\, q^{-m_{01}(s_0 - s_1)},
$$

with `q` the residue cardinality of `E`. Their quotient `r = N / D` is
$L(z)/(\varepsilon(z) L(1+z))$ for $z = s_0 - s_1$: this is the normalizing
factor `r(w, ·, s)` of Mœglin–Waldspurger. It depends on `s` only through `z`,
so the statement evaluates it at `s = (z, 0)`.

## The assertion

Let `L`, `e` be pair factors of the reference blocks of `(hat, low)` in the
sense of `NormalizedIntertwining.IsInversionPairFactors`, for the additive
character `ψW` and the self-dual measure `ν`. The statement asserts two things.

1. The reference blocks of `(hat, tgt₀)` have pair factors `L'`, `e'`.
2. On a punctured neighbourhood of `0` in `z`,

$$
\frac{N_{L}(z,0)\, D_{L',e'}(z,0)}{D_{L,e}(z,0)\, N_{L'}(z,0)}
 = \frac{\texttt{MixedSign.normalizer}(\texttt{diagonalA}(X_k))(z)}
        {\texttt{MixedSign.normalizer}(\texttt{swapRep}(X_k))(z)}.
$$

The left side is `r(w, (hat, low), (z, 0)) / r(w, (hat, tgt₀), (z, 0))`.
`MixedSign.normalizer` with argument `A` is the inverse of the product, over
`j ≠ k`, of the modified gamma factors `MixedCross.gamma` of `swapRep (X j)`
tensored with the conjugate `MixedCross.conjRep lift A`, for the character `ψ`
and the measure `μ`. So the right side is the quotient of Arthur gamma factors

$$
\frac{\gamma_A(z, \widehat\psi' \otimes {}^c\widehat\psi_0, \psi_E)}
     {\gamma_A(z, \widehat\psi' \otimes {}^c\psi_0^A, \psi_E)}.
$$

Its holomorphic extension at `0` is the scalar `c₀` of
`MixedPairRenormalizationStatement`. The identity is an identity of
meromorphic functions; it is stated on a punctured neighbourhood because the
individual factors can vanish at `z = 0`.

## Origin of the assertion

In the proof of Proposition 4.5.2, Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin restrict the normalized operator on $\pi_{\widehat\psi'} \times
\widehat{\mathcal I}_{\psi_0}$ to $\pi_{\widehat\psi'} \times \pi_{\psi_0^A}$. On
the restriction they get the normalized operator for $\pi_{\psi_0^A}$ times the
quotient of Arthur gamma factors above, evaluated at $s = 0$. That quotient is
the change of normalizing factor from the pair $(\widehat\psi', \widehat\psi_0)$
to the pair $(\widehat\psi', \psi_0^A)$. The present statement states the
identity of normalizing factors behind that step, in the Rankin–Selberg terms
used by `MixedOperators.IsReferenceTwistedValue`.

To get from the Rankin–Selberg side to the gamma factors one needs several
facts, and the assertion includes all of them:

- the Rankin–Selberg pair factors of the rows agree with the Artin factors of
  their parameters, through the correspondence `c`;
- the pullback by the twist `θ` corresponds to the conjugate-dual parameter;
- the parameters are conjugate self-dual, by the parity hypotheses;
- the factors are multiplicative over the summands of the parameter of `hat`;
- the L-factors are invariant under Galois conjugation;
- changing the additive character from `ψW` to `ψ` multiplies the two ε-factors
  by the same function. That function depends only on the dimension and
  determinant of the parameter, and these agree for `diagonalA (X k)` and
  `swapRep (X k)`.

## The sign of the ratio of the normalizers

`MixedNormalizerRatioSignStatement` has the hypotheses of
`MixedPairRenormalizationStatement` on `lift`, `ψ`, `μ` and the family `X`: the
self-duality of `μ` for `ψ`, a common parity `ε` of all `X j`, temperedness of
`X j` for `j ≠ k`, the shape of `X k` and positive dimensions. If the quotient

$$
z \mapsto \frac{\texttt{MixedSign.normalizer}(\texttt{diagonalA}(X_k))(z)}
               {\texttt{MixedSign.normalizer}(\texttt{swapRep}(X_k))(z)}
$$

extends holomorphically to `0` with value `c₀` (`ExtendsAtZero`), then `c₀` is
`1` or `-1`.

Unfolding `MixedSign.normalizer`, the quotient is the product over `j ≠ k` of

$$
\frac{\gamma_A(z, \widehat\psi_j \otimes {}^c\widehat\psi_0, \psi_E)}
     {\gamma_A(z, \widehat\psi_j \otimes {}^c\psi_0^A, \psi_E)},
$$

with $\widehat\psi_j$ the swap of `X j`, $\widehat\psi_0$ the swap of `X k` and
$\psi_0^A$ its diagonal restriction. Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, Lemma 1.7.3, p. 26: for conjugate self-dual representations `φ₁`, `φ₂` of
$W_E \times \mathrm{SL}_2(\mathbb C)$ with isomorphic restrictions
$\lambda_{\varphi_1} \cong \lambda_{\varphi_2}$ to $W_E$ (through
$w \mapsto (w, \mathrm{diag}(|w|_E^{1/2}, |w|_E^{-1/2}))$), the quotient
$\gamma_A(s, \varphi_1, \psi_E)/\gamma_A(s, \varphi_2, \psi_E)$ is holomorphic at
`s = 0` with value in $\{\pm 1\}$. The two tensor products in each factor are
conjugate self-dual because all `X j` have the same parity. Their
representations λ agree: for both $\widehat\psi_0$ and $\psi_0^A$ the
representation λ of the associated L-parameter is
$w \mapsto \psi_0(w, d_w, d_w)$, where $\psi_0$ is the parameter of `X k` and
$d_w = \mathrm{diag}(|w|_E^{1/2}, |w|_E^{-1/2})$. So each factor has value
$\pm 1$ at `0`, and so has the product. The statement asserts the resulting
sign, with `c₀` given through its holomorphic extension. The proof of
Proposition 4.5.2, p. 96, evaluates this quotient at `s = 0` and refers to
Lemma 1.7.3 for the holomorphy of the scalar.

## Sources

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, proof of Proposition 4.5.2, p. 96, the restriction of
$\widetilde R_P(\theta \circ w, \widetilde\pi_{\widehat\psi'} \boxtimes
\widetilde\pi_{\widehat\psi_0})$ to $\pi_{\widehat\psi'} \times \pi_{\psi_0^A}$ and
the resulting identity for $\beta(\psi' \oplus \psi_0^D)/\beta(\psi)$, and
Lemma 1.7.3, p. 26, for the sign; `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
