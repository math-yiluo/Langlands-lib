# Globalizing an unramified splitting character

`NormPowerExtension.globalize` proves `NormPowerExtension.Statement`.
It implements the p-adic character construction in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.9, p. 1253.
The proof rests on `WeilExtension.extend`, the extension criterion for
local two-term Weil classes. Four private lemmas carry the local
computations.

**Exponents (`exponent`).** By `valuedAdicCompletion_surjective`, choose
\(b\in E_v\) with valuation `WithZero.exp 1`. In this multiplicative
convention \(\|b\|>1\), so \(b\) is a unit and \(\log\|b\|>0\). For a
continuous character \(\eta\) of \(E_v^\times\) trivial on integral units,
set
\[
   s=\frac{\log(\eta(b))}{\log\|b\|},
\]
with the principal complex logarithm in the numerator. By
`HeckeCharacter.normPower_finiteComponent`, the finite component at
\(v\) of `HeckeCharacter.normPower` with exponent \(s\) sends \(b\) to
\(\exp(s\log\|b\|)=\eta(b)\). Both characters are trivial on integral
units (`HeckeCharacter.normPower_isUnramifiedAt`), so
`HeckeCharacter.finiteComponent_ext_of_generator` gives equality on all
of \(E_v^\times\).

**Galois invariance (`invariant`).** By
`HeckeCharacter.comap_normPower_algEquiv`, every norm power, hence the
tuple `powers E s`, is invariant under `ideleClassEquiv` of an
automorphism of \(E/F\).

**Lifting the kernel (`lifts`).** Let \(k\) lie in the kernel of the
projection of \(j\) to \(\mathrm{Gal}(E/F)\). The relative map
`S.conjLevelMap E r j` sends \(k\) to \(r\,j_E(k)\,r^{-1}\), whose
projection is again trivial. Since this conjugated map is a local
relative Weil map, `RelativeWeilGroup.ker_projection_comp_eq`
identifies that kernel with the range of `completionWeilMap`, which
gives \(y\in W_{E_v}\) mapping to \(k\).

**Local values (`local_powers`).** For such \(y\) and \(k\), apply the
relative idèle class inclusion to the class `toClasses` of \(j(k)\).
By `RelativeWeilGroup.conjugation` and `inclusion_toClasses`, the
action of the projection of \(r\) on this class has inclusion
`S.conjLevelMap E r j k`. The defining relation of
`IsLocalRelativeWeilMap` identifies this with the inclusion of the
single-place class of \(e(y)^{-1}\), where \(e(y)\) is
`reciprocityUnits`. Injectivity of the inclusion identifies the two
classes. By `invariant`, the norm powers of the class of \(j(k)\) are
the finite components at \(v\) of the norm powers, evaluated at
\(e(y)^{-1}\).

**The equivalence.** Given unramified coordinate characters
\(\eta_i\), take the exponents \(s_i\) of `exponent`. The character
\(\varphi\circ\texttt{powers}\,E\,s\) is trivial on integral units at
every finite place by `normPower_isUnramifiedAt`. Since \(\varphi\)
takes Galois-fixed values killed by \(d\), `invariant` gives
equivariance and the differential condition holds. The restriction to
the local kernel equals `character x` by `lifts`, `local_powers` and
the local presentation of \(x\). `WeilExtension.extend` then yields
the unique global class with this character localizing to \(x\).
Conversely, given exponents \(s_i\) and such a global class,
`WeilExtension.extend` gives the restriction identity. Then
`local_powers` presents `character x` by the characters
\(\eta_i\), the finite components at \(v\) of the norm powers, which are
unramified.
