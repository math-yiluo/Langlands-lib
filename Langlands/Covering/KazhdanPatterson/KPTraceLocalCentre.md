# Compatible local central characters

The map `coefficientScalarPower` prescribes the restrictions of a character on the center of the covering group along the coefficients and the lifted scalar powers.

## Origin

Flicker and Kazhdan, *Metaplectic correspondence*, §6, relate the central characters by $\omega(z)=\widetilde\omega(s(z^n I))$. In `KPTraceComparisonStatement` the local matching hypothesis `AreKPCentralAverageMatching` quantifies over all characters of the covering center with this restriction and the prescribed coefficient character. The construction below shows why this family is nonempty at the finite places under the hypotheses appearing in that statement. It is an algebraic construction. It makes no claim of continuity or compatibility with a single adelic character.

## The local criterion

Suppose $r>0$, the coefficient group $A$ has exponent dividing $n$, and the cocycle on diagonal matrices is `torusPairing H c`. The map into the center is
\[
 j(a,z)=\operatorname{inl}(a)\,s(z^n I),\qquad (a,z)\in A\times F^\times.
\]
`scalarPowerLift_mem_center` proves centrality. On two scalar powers the cocycle is trivial because its diagonal formula is bimultiplicative and its values have exponent dividing $n$. Thus the section in this expression is multiplicative, and the two factors commute.

`exists_compatible_centerCharacter_iff` proves that a character restricting to $\varepsilon$ on the coefficients and to $\omega(z)$ on $s(z^n I)$ exists if and only if $\omega$ kills $\mu_n(F)$. Necessity follows by evaluating at roots of unity. Conversely, if $j(a,z)=1$, projection and injectivity of the positive-rank scalar embedding give $z^n=1$. The section at the identity is the identity, so injectivity of `inl` gives $a=1$. Hence $\varepsilon(a)\omega(z)$ is trivial on the kernel of $j$. `exists_complex_character_of_ker_le` descends this character to the quotient by the kernel and extends it along the induced injection into the center by `Langlands.Topology.exists_complex_character_extension`.

## Finite places

The formula `kpFinitePlaceTwistedCocycle_apply` reduces the diagonal calculation to `WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal` under the prescribed Steinberg symbol condition. `exists_kpFinitePlace_compatible_centerCharacter` applies the criterion to the transported faithful coefficient character. Finally, `exists_kpFinitePlace_centerCharacter_matching` chooses this character before any test functions or measures, then specializes the universal matching condition to it for every $x$ with $x^n$ regular semisimple.
