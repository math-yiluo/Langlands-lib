# Infinitesimal characters under ordinary transfer

The lemma in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, IV.2.1, p. 443, says that if $g$ transfers $f$, applying
the image of a central differential operator to $g$ gives a transfer of
the result of applying the original operator to $f$. Here the underlying
ordinary data are those of Arthur, *A stable trace formula I*, §4.

`CentreActions` supplies the two local algebra actions in the invariant
polynomial models of `InfinitesimalCentre`, with descent to orbital
classes. They act on the joint smooth block for all infinite places, for
a chosen chart at one infinite place. The identification of these actions
with differential operators and the local transfer theorem are inputs.
`LocalInfinitesimalCompatibility` states the required local matching law
in classical coordinates with the specific map `C.centreMap h` of
polynomial algebras. The chart and Weyl comparison retain the local
hypotheses of `InfinitesimalParameters` and `InfinitesimalCentre`.

The proof extends both operators by the identity on the finite blocks.
`InfinityCompatibility.extend` and the transfer graph results give
`atPlaces` and `adelic` under `TransferData.Hypotheses`. We use the
transpose action on linear functionals by precomposition. If a stable
functional $s$ has infinitesimal parameter $\nu$ in the kernel character
fibre, the operator on the target associated to $p$ acts on $s$ by
\[
  p^{G'}(\nu)=p(i^{-1}(\nu+b)).
\]
Consequently the pullback along transfer satisfies the source eigenvalue
equations at $x=i^{-1}(\nu+b)$. `pullback_parameter` and
`pullback_parameterAt` establish this on the adelic and finite quotients.
`pullback_parameter_of_comparison` gives the equivalent formulation using
$[-\nu,x]=b$ of IV.2.1, p. 442. This uses the contribution $b$ from the
auxiliary embedding of I.2.8, pp. 44–45. The eigenvalue equations allow
the zero functional.
