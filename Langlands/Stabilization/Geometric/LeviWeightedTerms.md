# Weighted conversion at a single proper Levi

`LeviWeightedTermsStatement` isolates the passage from (10.9) to the inner sum of (10.3) in James Arthur, *A stable trace formula I. General expansions*, §10, pp. 135–136. Here the case `A` is the group $M$ and `L` describes its geometric domains. Its own proper Levis enter those domains. The argument works for an arbitrary case with the indicated hypotheses. It uses no induction on the ambient group.

Fix one test $f$. Use $W(\gamma)=I_M^{\mathcal E}(\gamma,f)$ on $\Gamma^{\mathcal E}(M,V,\zeta)$. The meaning of (6.4) and Proposition 6.2 in this calculation is the finite transfer row

$$
 T_W(\delta)=\sum_{\gamma\in\Gamma^{\mathcal E}(M,V,\zeta)}
     \Delta_M(\delta,\gamma) W(\gamma).
$$

`transferred` evaluates the row against the extension by zero. The local identification with the weighted value on a transferred stable index is an input to applications. For a pair $x=(M',\delta')$ on a proper datum, `properWeighted` uses $T_W$ at its image $\delta(x)$, with contribution zero if there is no image. `lower orbital x` is the stable coefficient on the auxiliary extension, extended by zero from its orbital domain. This convention requires the smaller auxiliary support when specializing the formula. The pairs retain their multiplicities even for equal images.

With $\epsilon(M)$ the quasi-split indicator, the equality is

$$
 \sum_x \iota(M,M') b^{\widetilde M'}(\delta') T_W(\delta(x))
 + \epsilon(M)\sum_{\delta\in\Delta(M,V,\zeta)} b^M(\delta)T_W(\delta)
 =\sum_{\gamma\in\Gamma^{\mathcal E}(M,V,\zeta)} a^{M,\mathcal E}(\gamma)W(\gamma).
$$

The distinguished term occurs only when $M$ is quasi-split. The hypotheses are `FormSupport` in the orbital range, `WeightedSupport` on this test, `Covers` on the extended domains and the vanishing in Global Theorem 1′(b) on $M$. In the application $M$ is proper and the last input is smaller-group induction. Part (a) is unnecessary. The vanishing restricts the distinguished term to the stable orbital domain. In the quasi-split case (7.2) also gives the ordinary coefficient sum over $\Gamma(M,V,\zeta)$ when the ordinary support is supplied. Identifying $W$ there with the invariant weighted integral is a separate local step.

`WeightedSupport` asks that the parts detected by $W$ meet each locally finite family in a finite set. The statement gives a sufficient condition in terms of one set bounded by test supports. It proves finiteness of the three families of summands on this test. The Weyl ratio $|W_0^M|/|W_0^G|$ is external to all three sums.
