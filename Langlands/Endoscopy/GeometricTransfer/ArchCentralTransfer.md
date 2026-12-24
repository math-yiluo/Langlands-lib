# Translation of archimedean geometric transfer

Let $L:I\to SI$ be a continuous linear test transfer. The condition
`Central.Carries L U O` means that precomposition with $L$ takes each stable
distribution over $U$ to a geometric distribution over $O$.
`Carries.restrict` is this transpose on the two subspaces.
`carries_of_parameters` derives the condition from `Parameters.transferOver`
under its hypotheses on Jordan parameters, finite parameter sets, matching,
density and continuity in the regular variable. `restrict_eq_transferOver`
identifies the resulting maps.

Suppose $z,w$ are aligned central points and are compatible with the strong
rows and the factors with multiplier $a$ in the sense of
`ArchCentralMatching`. Assume the factor law and compatible measures,
and that the matching rows determine the target. Write $u$ for the
projection of $w$ downstairs, and $P_z,P_w$ for the central pushforwards.
Applying a stable distribution to `Compatible.transfer` yields
`Compatible.transpose`. Since `stablePush` is surjective onto distributions
over $uU$, `Compatible.carries` deduces that $L$ carries $uU$ to $zO$ from
the original support condition. Thus `Compatible.supported` proves

$$
 L^*_{uU,zO}(P_w d)=a\,P_z(L^*_{U,O}d).
$$

Here the multiplier has the same direction as the test identity because
the distributions are complex linear. `Compatible.measured` proves the
formula with the dual Haar lines by taking coordinates in the chosen
source and downstairs target measures. Only the matching identity uses
strong rows. Neither semisimple set has to consist of regular elements.

The derivation combines the regular transfer formulas and the definition
of geometric distributions in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.2.2–4, pp. 29–35 and I.5.2,
pp. 120–122. The archimedean support argument parallels `CentralSupport`.
