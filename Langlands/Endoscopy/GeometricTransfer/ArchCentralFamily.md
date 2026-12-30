# Localization at finitely many twisted central origins

`CentralFamily` gives a finite central case of the decomposition by
semisimple support used in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.5.2 and I.5.5(3), pp. 120–122
and 130. The spaces here use the quotient topology of `ArchIntegrals`.

Let \(C_i\) be a finite family of rational semisimple points fixed by
all geometric twisted conjugations, with bases \(c_i\). The set
`origins C` consists of the distinct bases. The family can be empty or
have repetitions. Fix a closed matrix embedding \(\rho\) of the
connected reductive group. The invariant `value C ρ` at \(x\) collects,
for every \(i\), the coefficients below the leading term of
\[
  \det(XI-(\rho(xc_i^{-1})-I)).
\]
The equivalences for the source and target use their respective orbital
integrals, including the convergence hypotheses in `ArchIntegrals` and
stable representatives for stable summation.

Suppose a semisimple \(x\) has the same value as \(c_i\). Its
\(i\)-th coordinate vector vanishes. The single-origin fiber calculation
in `CharacteristicSupport` puts the semisimple part of \(x\) at \(c_i\),
so \(x=c_i\). Thus `index` identifies the origins with their image in the
product space. All coordinates factor through the Jordan semisimple part.
Consequently `fiber` cuts out the entire Jordan fiber at each origin and
`support` cuts out their union.

Smoothness of the product parameter follows componentwise from
`ArchCharacteristic`, also after projection from an auxiliary group.
`sourcePartition` uses the resulting smooth cutoffs on the source.
`target` supplies the parameter for `TargetFibers`, and `piece` identifies
each semisimple piece with a singleton. `GermPartition.reindex` expresses
all three partitions in terms of the original points.

The complex linear equivalences `sourceSum`, `auxiliarySum` and
`stableSum` send distributions at the individual origins to their sum.
The first two retain the finite rational orbit support condition, imposed
downstairs for the auxiliary space. The stable space uses continuous
functionals with the prescribed support on the stable quotient. Finally,
`stable_sum_iff` reindexes the stability criterion of `ArchStablePartition`.
An auxiliary sum kills the common kernel of stable orbital integrals if
and only if every component does.
