# Mixedness through arithmetic realization

`arithmeticMixed` proves [ArithmeticMixedStatement](ArithmeticMixed.md).
Let $X$ and $Y$ be separated schemes of finite type over a finite field
$k$, with $\ell$ prime and invertible in $k$. Fix an embedding
$\iota:\overline{\mathbf Q}_\ell\to\mathbf C$. Write $R_X$ for Weil
realization. An arithmetic bounded constructible complex $K$ is mixed if
$R_X K$ admits a real upper weight bound.

The proof first transports the [closure properties of `WeilMixed`](WeilMixedProof.md).
Realization carries a retract diagram to a retract diagram.
By `weilRealization_triangulated` it preserves zero objects, commutes
with shifts and carries distinguished triangles to distinguished
triangles. Applying these facts to the defining condition on $R_X K$
gives the instances `ArithmeticMixed.retracts` and
`ArithmeticMixed.triangulated`.

## The comparison for ordinary direct image

Let $f:X\to Y$ be separated and of finite type. The theorem
`boundedConstructible_rightDerivedLowerStar_obj` supplies the restriction
of $Rf_*$ to bounded constructible complexes. For this restriction
`realizationPushIso` constructs a natural isomorphism
$$
 R_Y Rf_* \simeq Rf_*^{\mathrm{Weil}} R_X.
$$
To construct it, include the target category of Weil complexes into the
derived category of Weil sheaves and apply the equivalence with the
condensed model. In this model `finiteBaseNativeDescentComparison`
identifies $R_Y$ with pullback to the geometric fibre equipped with
Frobenius descent. Use `geometricFiberWeilRightDerivedLowerStarIso` in
reverse to move this pullback past $Rf_*$. The comparison uses base
change along the weakly étale geometric projection and the Frobenius
compatibility `upperStarWeilCompatible`.

Now use `finiteBaseNativeDescentComparison` on $X$ in reverse to recover
$R_X$ and `directTraceCondensedComparison` in reverse to recover the Weil
direct image. Postcomposition with the inclusion followed by the
equivalence is fully faithful, so this composite lifts to the required
natural isomorphism.

## Transport of mixedness

Apply [mixedDual](MixedDualProof.md) to the realized objects. Transport
mixedness along the inverse comparisons for $f^*$, $Rf_*$ and $Rf_!$,
respectively `weilRealizationUpperStarIso`, `realizationPushIso` and
`weilRealizationLowerShriekIso`. The last comparison applies to every
choice of compactification. The lemmas `ArithmeticMixed.pull` and
`ArithmeticMixed.push` extract the pullback and ordinary direct image
conclusions for use on individual objects.
