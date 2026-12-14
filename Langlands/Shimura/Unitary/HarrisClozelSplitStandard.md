# Split local transfer and standard spherical tests

Let the completion of a finite dimensional algebra at a finite place admit a matrix splitting $s$ of size $r+1$. The function `splitStandard s i` pulls the standard spherical Hecke element of index $i$ back through the corresponding chart on units. It is a rational level test for the inverse image $J$ of the integral general linear group. `splitStandardTest` packages the same function as a Schwartz–Bruhat test. At index zero this is the indicator of $J$.

## Origin and proof

This is a consequence of the definition `IsSplitLocalTransfer` and the transport of level actions. The splitting witnessing local transfer may differ from $s$. By `exists_unit_conj_of_charts` the two splittings differ by conjugation by a unit $u$. Applying the representation to $u^{-1}$ and composing with the given intertwiner proves `IsSplitLocalTransfer.equiv` in the chosen chart. The rationality and invariance properties follow by pullback from `rationalStandardHecke`. The identity double coset gives the index-zero formula.

For a local realization $S$ and its split transfer $τ$, `splitStandard_fixed` identifies nonvanishing of the fixed spaces. `levelScalar_iff_standard` gives `splitStandard_scalar` for any rational level element representing the test. For smooth $τ$ and any Haar measure, `splitStandard_integrated` shows that the integrated action of test $i$ equals $z$ times the action of test zero exactly when the standard operator acts by $z$ on all spherical vectors of $S$. Indeed `IsRationalLevelTest.exists_hecke` supplies the rational element, and `scalar_iff_integrated` compares actions using the same volume on both sides.
