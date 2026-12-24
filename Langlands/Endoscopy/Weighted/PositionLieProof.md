# Weighted Lie localization over compact open positions

`Langlands.Endoscopy.Weighted.positionLie` proves
[`PositionLieStatement`](PositionLie.md). It applies
`positionLie_of_positionIntegral` to `positionIntegral`, the proof of
[`PositionIntegralStatement`](PositionIntegral.md) in
[`PositionIntegralProof`](PositionIntegralProof.md).

## The reduction

`positionLie_of_positionIntegral` shows that `PositionIntegralStatement`
implies `PositionLieStatement`. It takes the
[Arthur integrand](IntegralNormalization.md)

$$
\Phi(q) = w(Y(q)) \cdot \phi_f(q),
$$

where $w(Y(q))$ is the volume of the convex hull of $Y(q)$ (`arthurWeight`)
and $\phi_f(Sg) = f(g^{-1}x)$ is the orbit function of $f$ on
$S\backslash G$, with $S$ the stabilizer of $x$. It applies
`PositionIntegralStatement` to $\Phi$ with $T$ the stabilizer of $b$ in $H$.

1. Support. If $\Phi(Sg) \ne 0$, then $f(g^{-1}x) \ne 0$, since the hull
   factor multiplies it. The support hypothesis of `PositionLieStatement`
   then places $g$ in some piece $j(H)\,n_i\,K$. This is the support
   hypothesis of `PositionIntegralStatement`. Its other hypotheses are
   hypotheses of `PositionLieStatement` as stated.
2. Pullback of the test. For $k \in K$ and $h \in H$,
   $\Phi(\Psi_{n_i}(Th, k))$ has orbit factor
   $f((j(h)\,n_i\,k)^{-1}x)$. By the test pullback hypothesis this is
   $f'_i(h^{-1}b)$, the orbit function of $f'_i$ on $T\backslash H$ at $Th$.
   The hull factor is $w(Y(\Psi_{n_i}(Th, k)))$ on both sides. So on
   $T\backslash H \times K$ the integrand $\Phi \circ \Psi_{n_i}$ agrees with the integrand
   of `positionLieIntegral`.
3. Integrability. `PositionIntegralStatement` gives integrability of
   $\Phi \circ \Psi_{n_i}$ for $dT \otimes dg|_K$. The second coordinate
   lies in $K$ almost everywhere for this measure, so by step 2 the two
   integrands agree almost everywhere. Integrability transfers to the
   integrand in `PositionLieStatement`.
4. The identity. `weightedLieIntegral` is
   $\Delta(x) \int_{S\backslash G} \Phi\,dS$, with $\Delta$ the
   discriminant factor. `PositionIntegralStatement` writes the integral as
   $\sum_i m_{n_i}^{-1} \int_K \int_{T\backslash H} \Phi(\Psi_{n_i}(q,k))\,dT\,dg$,
   where $m_{n_i}$ is `positionMass`. By step 2, for $k \in K$ the inner
   integral is the Arthur integral in `positionLieIntegral`. Substituting
   $\Delta(x) = c\,\Delta(b)$ gives the summand
   $(c / m_{n_i}) \cdot \Delta(b) \int_K (\cdots)\,dg$, which is
   $(c/m_{n_i}) \cdot$ `positionLieIntegral`.
