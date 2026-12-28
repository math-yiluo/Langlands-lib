# The ordinary and principal maps on the parabolic null space

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 27–39, gives the domains of (3.1) and (3.2), constructs orbital
functions from the cancellations (3.3)–(3.7), and records the compact
corrections in (3.8)–(3.9). This module combines the corresponding local
arguments in the source model over a nonarchimedean local field of
characteristic zero.

Write $q$ for the map to the ambient orbital quotient, $T$ for the
translated unipotent bases with their parabolic subset, and $C$ for the
central data of the Levi. The domain of `TranslatedUnipotent.ordinary_map`
is `T.zeroSpace q`, the common kernel for the parabolic subset at all
translates. The domain of `principal_map` is `T.unsZeroSpace q S.ambient`,
its intersection with the inverse image of the stable kernel. The input
model must supply $q$ and the bases, including the identification with
the intended central character tests. `LocalTestDomain` gives the induction
criterion for the parabolic subset.

`SourceCentre.Realizes` relates a linear cuspidal map $\epsilon$ to a
linear map $\kappa$ into compact tests modulo the centre. It asserts

* $\epsilon(f)+[\theta(f)]=[\kappa(f)]$ in the almost compact orbital
  quotient of $C$,
* the common regular evaluations characterize $\epsilon(f)$ uniquely,
* the pairing with every geometric distribution in the row dual has
  finite height support and gives the prescribed value.

In the ordinary case that value is
$I_M^{\mathcal E}(\gamma,qf)-I_M(\gamma,qf)$, with
$\theta=\theta_M^{\mathcal E}-\theta_M$. In the principal case it is
$S_M^G(\delta,qf)$ for the indicated system $B$, with the stable correction
`m.θM`. `Evaluations.ordinary_dual` and `Evaluations.stable_dual` identify
the two duals. Cuspidality is relative to the supplied family of descent
diagrams. Taking all proper Levi inclusions as that family tests all the
constant terms by `ordinary_iff_constant` and `stable_iff_constant`.

The inputs `OrdinaryTop` and `PrincipalTop` describe the ambient germs
independently of $f$. The descent alternative gives common lower
expansions in the ordinary case and stable lower lifts in the principal
case. At a central translate the ordinary coefficients outside the
parabolic subset must agree, and the principal coefficients there must
vanish for nonstable basis elements. The proofs apply `ordinaryCentral`
and `stableCentral` to supply the missing parabolic vanishing. The
principal proof also extracts instability from membership in its domain.
`Evaluations.ordinary_germs` and `stable_germs` then use the indicated
developments, convergence at the centres and the induction hypotheses.
Comparison or stability at the given triplet and Levi is not a premise.

The identities with the original weighted integrals and the support
conditions on the compact modifications give `ordinary_bound` and
`principal_bound` on the chosen height section. The shifted regular locus
and the central transformation law for the prescribed values are explicit
hypotheses. The vanishing lemmas of `LocalSourceDescent` apply at each
induced regular row. `SourceCentre.exists_cuspidal` now constructs both
linear maps by interpolation and extends the equalities to the singular
fibres. Thus the conclusions are conditional on the stated local
developments, descent and central comparisons, compact modifications
and central data.
