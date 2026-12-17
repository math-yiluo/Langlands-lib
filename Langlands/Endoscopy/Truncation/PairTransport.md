# Changing variables in a constant term

`PairTransportStatement` concerns an affine connected reductive group $G$ locally of finite type over a number field $F$, a maximal split torus $i$ with monomorphic inclusion, and a generic cocharacter $\nu$. Write $A=G(\mathbb A_F)$ and $\Gamma$ for the image of $G(F)$ in $A$. For an $F$-automorphism $e$ let $b$ be its map on $A$. The first assertion is $b^{-1}(\Gamma)=\Gamma$.

Let $J,J'$ be subsets of the simple relative roots. `MatchesPair` means that the inverse images under $e$ of the standard parabolic and unipotent radical at $J'$ are exactly those at $J$, as subgroup functors on all test schemes. Under these conditions `TransportsPair` asserts the following.

* There is an equivalence $P_J(F)\backslash G(F)\simeq P_{J'}(F)\backslash G(F)$ taking the class of $\delta$ to that of $b\delta$, using the rational images in $A$.
* Let $\omega:A\to S^1$ be a continuous character trivial on $\Gamma$ and on $N_{J'}(\mathbb A_F)$ (`TrivialOnRadical`). Let $\varphi:A\to\mathbb C$ be measurable, bounded on compact sets and left $\Gamma$-invariant. For arbitrary $a,x\in A$ define
  $$ (U\varphi)(x)=\omega(b(xa))\varphi(b(xa)). $$
  Both constant-term integrands below are integrable on their respective rational radical quotients with normalized Haar measure, and
  $$ (U\varphi)_{P_J}(x)=\omega(b(xa))\,\varphi_{P_{J'}}(b(xa)). $$

The formula for `weighted` uses the argument map $b=\theta^{-1}$ in the convention of `RationalPullback.action_apply`. This is the action in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, p. 1204, with the rational representative absorbed by invariance. The constant term is the integral entering Arthur's truncation in *An introduction to the trace formula*, §13, p. 68, (13.1). Here the formula uses `ArthurTruncation.constantTerm` on the full adelic group. There is no truncation parameter or assertion of convergence of a coset sum in this result.

The change of variables is derived from functoriality on rational and adelic points. The parabolic equality identifies the left cosets. The radical equality identifies the quotients and transports their mass-one measures by `AdelicSubgroupQuotientTransport`. In the integrand the multiplier at $b(nxa)$ reduces to the one at $b(xa)$ by triviality on the target radical. Rational invariance removes the choices of representatives and boundedness on compact sets gives integrability as in `ArthurTruncation.hasConstantTerm_of_locallyBoundedInvariant`.
