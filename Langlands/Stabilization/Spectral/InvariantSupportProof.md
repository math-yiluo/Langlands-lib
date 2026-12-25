# Proof of support on invariant labels

The theorem `invariantSupport` derives the support restriction for the normalized operators of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1206, from twisted covariance. The argument works for the main representation and for each induced representation separately.

## Comparison on one vector

Suppose an irreducible subspace $W$ and its twisted image $U_0 W$ are selected for the same label, with $U_0$ covariant for $\theta$. Choose a nonzero smooth level-fixed vector $v$ in $W$. Its image $U_0v$ is nonzero and level-fixed by covariance and triviality of $\omega$ on the level. Push a finite transversal of $K g K/K$ through $\theta$. The value of $\omega$ on every representative is $\omega(g)$, so the Hecke sum at $\theta g$ gives both $c(\theta g) U_0v$ and $\omega(g)c(g)U_0v$. Cancel the vector. The existence of transversals in the adelic application follows from `outside_transversal`.

For the infinitesimal equation, take any lift and algebra endomorphism as in `CompatibleInfinitesimal`. With the character twist on the source, $U_0$ intertwines the actions at infinity along the lift. The smooth-vector transport formula `envelopingAction_twistedSmoothMap` introduces the inverse differential on the center. The identity `envelopingAction_characterTwist` then shifts by the differential of the character. Applying the two infinitesimal eigenvalue equations and cancelling $U_0v$ proves the required equality.

## Orthogonality and compression

The actual operator $U$ has covariance for $\operatorname{Ad}(a)\theta$. Set $U_0=\rho(a^{-1})U$. This removes the inner conjugation, and $U$ and $U_0$ send the isotypic part of $W$ into the same isotypic part. If the latter coincides with any selected part, equivalence of irreducibles transfers selection to $U_0W$. The previous comparison would imply both invariance equations.

Thus for a label failing invariance, the image part is orthogonal to every selected part and hence to their closed span. An operator $X$ in the bicommutant preserves that image part. The preimage under $XU$ of the orthogonal complement of the selected span is closed and contains every selected part. This proves vanishing of the compression to the entire span.

## From operators to the radius sum

`SelectedTrace.action_bicommutant` applies to the normalized integrable test. The main covariance is part of the datum and `ProperTerms.twistCovariant_twistOp` supplies the proper covariances. Each operator trace is therefore zero for a label failing invariance. The Fourier integrand vanishes at every frequency and every external height. Finally `tsum_subtype` expresses each radius sum on the ambient label type using an indicator. The indicators can differ only on labels whose coefficient is zero, so the summands agree pointwise.
