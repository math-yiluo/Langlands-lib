# Holomorphy and tempered growth of the unramified character

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.1, pp. 1182–1183, give the growth lemma for the unramified weighted
character. `UnramifiedGrowthStatement` implements its reduction by descent
(1) of p. 1181 to estimates for individual symmetric logarithmic derivatives.

## Parameters and terms

Use the Euclidean structure to identify the full imaginary parameter space
$i\mathcal A_{\tilde M}^*$ with a real space $E$. Accordingly `S.aM = ⊤`.
Write $A_L$ here for the real split subspace `S.a l`. For every pair $(P,Q)$
in the descent at $L$, require $A_L\subset A_P$ and $A_L\subset A_Q$.
`axis` parametrizes the imaginary axis in the complex parameter space $V$ by
$E$. The proof uses only its real linearity and the stated compatibilities.

Use a decomposition with opposite weights grouped. At each leaf and each Levi,
`WeightBlock.value` is one of three terms.

* At the base the value is one, the normalized family value of relative rank zero.
* For a noncontributing block in positive rank the value is zero.
* On a relative line use `rankOne D (p z)` with the normalization of p. 1179.
  Here $p$ is a continuous complex linear form with
  $p(\mathrm{axis}(x))=i q(x)$, where $q:E\to\mathbb R$ is surjective with
  kernel $A_L$. The finite tuple $D$ gives the pairs and their differentials
  in this line coordinate. `ScalarBounds` assumes polynomially weighted
  integrability of each regularized symmetric derivative on the scalar axis,
  as in `RankOneStatement`.

`UnramifiedSystem.character` applies the ordinary descent recursion to these
values, using the actual Euclidean coefficients `descentD`. Each join is

$$
 r_L(z)=\sum_{P,Q} d_{\tilde M}^L(P,Q) r_P^{(1)}(z)r_Q^{(2)}(z).
$$

The assertion applies to every such tree, including a tree consisting of one
leaf. It assumes the scalar estimates from the analytic side of the twisted
trace formula. It does not require a polynomial bound on pointwise values or
derivatives, or an estimate on the full character.

## Conclusion

At each Levi the character $r_L$ is complex analytic at all points of the
imaginary axis. Its restriction $R_L=r_L\circ\mathrm{axis}$ is invariant
under translation by $A_L$. For every additive Haar measure $\mu$ on $E$
there is a natural number $n$ with

$$
 \int_E |R_L(x)|(1+\|x\|)^{-n}\,d\mu(x)<\infty.
$$

This is `GlobalWeightedCharacter.WeightedL1`. The pairing
$f\mapsto\int_E R_L(x) f(x)\,d\mu(x)$ defines a continuous complex linear
functional on the Schwartz space, with no complex conjugation in the pairing.
