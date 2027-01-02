# A rational origin and the two actions of the dual twist

`Langlands.Stabilization.Descent.ParticularDual.origin` proves
[`OriginStatement`](ParticularOrigin.md). For the given number field and
splitting data $d$, write $e$ for `pinnedTwist d θ` and $C$ for its
contravariant coweight map. The rational point $a$ and the pinned arrow $b$ realizing
$\operatorname{Int}(a)\circ\theta$ after base change are given.

## Recovering the pinned arrow

By `CentralFibre.pinned_rigid`, $b$ is the chosen pinned lift of the based
projection of its group isomorphism. Substituting the given description of
that isomorphism identifies the projection with the based twist at $a$.
Since `pinnedTwist.changeOrigin` removes the inner correction, this
projection equals $e$. Thus `isoOfRootDatumEquiv_indexEquiv` identifies
the root permutation of $b$ with that of $e$, and
`basedRootDatumAutTorusLift_cocharacter` gives
$$
  b_*\nu=C^{-1}\nu
$$
for every cocharacter of the pinned torus. The rational splitting ensures
that each Galois automorphism preserves the base. Hence
`starAction_eq_galoisAction` identifies the star action with the given
Galois action.

## Root indices and evaluation on the dual torus

The scheme twist is `dualPinnedAction` applied to $e^{-1}$. The lemma
`dual_lift` transports this inverse by `flipBased` and `splitOuterEquiv`
to the root datum of the split complex dual. Both identifications preserve
the root indices. The chosen pinned lift has the required underlying group
isomorphism by definition, and its index permutation is therefore the
inverse of the permutation of $b$.

Apply `dualTwist_spec` with the identity homomorphism on the absolute
Galois group. Its scheme and torus conclusions are independent of this
choice. The scheme twist is unchanged at $a$, and finite geometric outer
order gives a positive power of the scheme twist equal to one. For each
dual torus point $\kappa$, the same theorem supplies a point $\kappa'$
whose section is the image of the section of $\kappa$. Its evaluation
formula becomes
$$
  \kappa'(\nu)=\kappa(C^{-1}\nu)=\kappa(b_*\nu).
$$
Thus the evaluation uses the forward map on the entire cocharacter lattice.
