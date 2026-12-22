# Invariant labels in the normalized discrete distribution

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1206, impose twisted invariance conditions on the data indexing the discrete terms. `InvariantSupportStatement` formulates a consequence for the normalized operators in `TwistedDiscrete.NormalizedDiscrete`. It uses the character convention of `TwistCovariant`.

For a label $s=(\nu,c)$, `IsInvariantLabel` asks for both of the following equations.

* On the adelic group away from $V$, the Hecke values satisfy $c(\theta g)=\omega(g)c(g)$.
* On the center of the complexified enveloping algebra at infinity, $\nu(\operatorname{shift}_{d\omega}(\varphi z))=\nu(z)$. Here $\varphi$ acts on generators by the differential of the inverse of a lift of $\theta$, and the shift sends $X$ to $X+d\omega(X)$. `CompatibleInfinitesimal` quantifies over all such lifts with smooth inverse, proofs of smoothness of the restricted character, and center-preserving endomorphisms with this generator action. It makes no existence assertion for these data.

Assume the outside level is compact, membership in it is preserved and reflected by $\theta$, the away group maps into itself, and $\omega$ is trivial on the outside level. For any Haar-integrable test and finite proper family as in `NormalizedDiscrete`, failure of either condition forces the main operator and each proper operator in `piDisc` to vanish at every frequency. Hence the Fourier coefficient vanishes at every height.

Consequently `atRadius` is unchanged when any set of labels is restricted to its invariant members, for any radius function and any radius. This is a support identity for the two `tsum` expressions. Summability and the choice of an exhaustive set of labels are separate questions.
