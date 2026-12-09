# The Hecke extension of the quasicharacter of the rank-two Gauss sum series

This module constructs the Hecke character \(\varphi_1^n\) attached on p. 131 of
Kazhdan–Patterson [1] to a `KPGaussSeriesCharacter K S n` \(\varphi\). Such a \(\varphi\) is a
continuous character of the local power group `KPGaussLocalPowerGroup K S n` that is trivial on
the diagonal image of `kpGaussModulusUnits S n`, the group \(U_n(\mathfrak A)\) of p. 131 of [1]
(the field `trivial_on_units`). The module proves that this Hecke character is the unique one
satisfying `KPGaussSeriesCharacter.IsHeckeExtension φ`. The triviality on \(U_n(\mathfrak A)\) is
what makes the construction possible: the pulled-back character must be trivial on the diagonal
\(S\)-units. The main result is
`existsUnique_isHeckeExtension`, under the hypothesis that the ring \(R=\mathcal O_{K,S}\) of
\(S\)-integers is a principal ideal domain (assumption (A) on p. 128 of [1]). Everything is in
the namespace `Langlands.KazhdanPatterson.KPRankTwoGaussHecke`.

## The lifted character

`powComponents` is the continuous homomorphism from the ideles to the local power group that
takes the archimedean components and the components at \(S\) of an idele and raises them to
the \(n\)-th power. `liftedCharacter φ` is \(\varphi\) composed with it. On the diagonal image of
an \(S\)-unit \(u\) it is trivial (`liftedCharacter_sUnit`), because \(u^n\) lies in
\(U_n(\mathfrak A)\) (`pow_mem_kpGaussModulusUnits`) and \(\varphi\) is trivial there. On a
principal idele \(a\) that is a unit outside \(S\) it is also trivial
(`liftedCharacter_diagonalUnits`); this uses `diagonalUnits_mem_sIntegralIdeles_iff`, by which
such an \(a\) is an \(S\)-unit.

## Extension to all ideles

`sIntegralIdeles S` is the open subgroup of ideles whose components outside \(S\) are units
(`isOpen_sIntegralIdeles`). `exists_mul_mem_sIntegralIdeles` writes every idele as a principal
idele times an \(S\)-integral one. The divisor of the idele outside \(S\) is the divisor of an
element of \(K^\times\), because \(R\) is principal. `principalPart` chooses this element, and
`extendedCharacter φ` takes \(x\) to the lifted character of \(k^{-1}x\), where \(k\) is the
principal part of \(x\). `liftedCharacter_eq_of_mem` shows that the value does not depend on the
choice of \(k\), since two choices differ by a principal idele that is a unit outside \(S\).
This gives a homomorphism, trivial on principal ideles (`extendedCharacter_diagonalUnits`). It
agrees with the continuous lifted character on the open subgroup `sIntegralIdeles S`, so it is
continuous (`continuous_extendedCharacter`, using
`Langlands.Topology.continuous_monoidHom_of_open_subgroup`). `heckeExtension φ` is the
resulting Hecke character.

## The Hecke extension property

`heckeExtension_finiteComponent` and `heckeExtension_infiniteComponent` identify the local
components of `heckeExtension φ` with the lifted character on ideles supported at one place.
`powComponents_finiteIdeleInclusion_of_not_mem` shows that a unit at a finite place outside
\(S\) has trivial power components, so the character is unramified there.
`powComponents_finiteIdeleInclusion` and `powComponents_infiniteIdeleInclusion` compute the
power components at the places of \(S\) and at infinity. `prod_mulSingle_mul_prod_mulSingle`
collects these into one element of the local power group. Together they prove
`isHeckeExtension_heckeExtension`.

## Uniqueness

`localPart x` is the idele with the archimedean and \(S\)-adic components of \(x\) and all
other components equal to one. A Hecke extension \(\chi\) of \(\varphi\) evaluates it through the
second clause of `IsHeckeExtension` (`onIdeles_localPart`). An \(S\)-integral idele is its local
part times an idele of integral units that is one on \(S\) (`exists_eq_localPart_mul`). The
kernel of \(\chi\) is a closed subgroup containing the local integral units outside \(S\), by the
unramified clause. `Langlands.Global.RankinSelbergGlobal.CentralSign.integralUnitIdeles_mem_of_units` shows that such a subgroup contains every
idele of integral units that is one on \(S\). It follows the argument of
`Langlands.Global.IdeleDensity.integralUnitIdeles_mem`, with a hypothesis on the local units
only. So
`onIdeles_integralUnitIdeles` holds, and two Hecke extensions agree on `sIntegralIdeles S`
(`onIdeles_eq_of_mem`). Every idele is a principal idele times an \(S\)-integral one, and Hecke
characters are trivial on principal ideles. Hence two Hecke extensions agree on all ideles
(`eq_of_isHeckeExtension`).

## Reference

[1] D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de
l'IHÉS 59 (1984), §II.3, pp. 128–131.
