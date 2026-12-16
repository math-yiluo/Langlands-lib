# Finiteness of local Galois H¹ for tori

`Langlands.GroupScheme.localTorusH1Finiteness` proves
`LocalTorusH1FinitenessStatement`. The family in `HasFiniteGaloisH1` may
contain several representatives of one class. For each continuous cocycle
$c$ it supplies an index $i$ and a single point $t\in T(K)$ such that

$$c(\sigma)=t^{-1}r_i(\sigma)\,\sigma(t)\qquad(\sigma\in\operatorname{Gal}(K/F)).$$

`IsMaximalTorus.hasFiniteGaloisH1` applies this to the domain of a given
maximal torus embedding, retaining the chosen algebraic closure $K$.

## Reduction to one finite extension

The torus is affine by `SplittingAssembly.isAffine_of_isTorus`. Embed the
finite Galois splitting field from `torusFiniteGaloisSplitting` into $K$
and take its normal closure $E$ in $K$. Splitting persists up this tower.
We use the same $E$ for every class.

For a split torus, `TorusH1.split_coordinates` identifies its affine points
with a finite product of multiplicative groups. The splitting isomorphism
and the projections to the factors are defined over the splitting base, so
`GaloisPoint.gm_units_conjugate` identifies the action over that base with
the coordinate actions. `split_coboundary` applies Mathlib's Hilbert 90
(`groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`) in
each coordinate for a finite extension. `split_coboundary_of_finite` uses
`GaloisCocycleFiniteRecovery` to pass through such an extension and extend
the resulting point back to the original coefficient field.

Restrict $c$ to $\operatorname{Gal}(K/E)$, transporting it to affine points
of $T_E$ by the coefficient and base change equivalences. If $c$ is trivial
on the subgroup fixing $L/F$ finite, the restriction is trivial on the
subgroup fixing the compositum $EL/E$ (`restrict_finite`). The split
argument thus gives $b$ with $c(\sigma)=b^{-1}\sigma(b)$ on the restriction.
Changing the cocycle by $b^{-1}$ makes it trivial on this entire subgroup
(`trivial_on_splitting_field`). Now `descent` applies finite recovery again,
this time over $F$, to obtain a cocycle of $\Gamma=\operatorname{Gal}(E/F)$
with values in $A=T(E)$. The comparison with its inflation uses
`relativeRationalExtend_rationalValue`.

## Finitely many normalized cocycles

Put $d=|\Gamma|>0$. The group $A$ is isomorphic to a finite product of
copies of $E^\times$. At this step we use only the group isomorphism.
The $\Gamma$-action can mix the coordinates.

* `finite_power_cover` chooses a finite set $S$ meeting every coset of
  $A^d$. The local field structure on $E$ comes from
  `LocalField.FiniteExtension`. In each coordinate the result
  `GaloisCohomology.Local.finite_quotient_range_powMonoidHom` applies
  since $d$ is nonzero in $E$. Its finite test records the valuation
  modulo $d$ and the unit part modulo $d^2\pi$ for a uniformizer $\pi$.
  Hensel's lemma puts the kernel inside the subgroup of powers.
* `finite_roots` embeds every fibre of the power map into a finite product
  of root sets of nonzero polynomials $X^d-y_j$ over $E$.

For a cocycle $z$ of $\Gamma$ set $P=\prod_{\tau\in\Gamma}z(\tau)$.
Multiplying the cocycle identities and reindexing by left translation gives
$z(\sigma)^d\sigma(P)=P$ (`prod_cocycle`). Write $P=a^dp$ with $p\in S$.
The cohomologous cocycle $r(\sigma)=a^{-1}z(\sigma)\sigma(a)$ then satisfies

$$r(\sigma)^d=p/\sigma(p).$$

For each $p$, membership in the corresponding finite product of root sets
leaves finitely many possibilities for $r$. `finite_representatives`
enumerates the cocycles satisfying these equations for some $p\in S$ by
`Fin n`. The change back to $z$ uses the point $a^{-1}$.

Finally `inflate` extends the representative values to $T(K)$ after
restriction of automorphisms to $E$. Each resulting cocycle is trivial on
the subgroup fixing $E$. In `of_splitting_field` the extended finite-level
comparison point multiplied by the descent comparison point gives the
required $t$.

## Origin

This argument derives an auxiliary cohomological input for the rational
conjugacy assertion of David Renard, *Représentations des groupes réductifs
p-adiques*, 9 July 2026, § V.2.1, printed p. 104 (PDF p. 110), paragraph
on maximal tori. The statement page gives the source identifier and hash.
The finite-representative argument above is internal to this development.
