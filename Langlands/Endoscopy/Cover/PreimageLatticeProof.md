# Comparing the projections modulo coroots

`preimageLattice` proves [PreimageLatticeStatement](PreimageLattice.md). The two identities on
the diagonal follow by applying base change and postcomposition to $ri=0$
and $ti=d$. For the square in the algebraic fundamental group we use the
following argument for the preimage in Kaletha, *Covers of reductive groups
and functoriality*, Construction 2.7.1, pp. 37–38.

All subsequent comparisons take place over the separable closure.
Choose a geometric conjugator $g$ carrying the
second maximal torus $S$ to the first one $T$, with resulting isomorphism
$e:S\to T$. Write $p:C\to G$ for the simply connected derived map,
$j:T\to G$ and $b:S\to G$ for the inclusions. `PreimageLattice.equation`
transports the pullback equation $p(y)j(t)=b(r)$ to the extension field.
Then as points over the auxiliary torus $R$ we have

$$j(e(r)-t)=g b(r) g^{-1}j(t)^{-1}=[g,b(r)]p(y),$$

using additive notation for morphisms into $T$. The commutator lifts to
$C$ by `IsSimplyConnectedDerivedCover.exists_comp_eq_commutator`. Multiply
that lift by $y$ and use the defining pullback of $U$ to lift $e(r)-t$
to a morphism of schemes $v:R\to U$. In `PreimageLattice.normalize`,
translate by $v(1)^{-1}$, preserving the projection because $e(r)-t$
is a homomorphism. The resulting pointed morphism between tori is a
homomorphism by `IsTorus.homOfPointedMorphism`.

Consequently `PreimageLattice.factors` writes $er-t=du$ for a torus
homomorphism $u:R\to U$. On any cocharacter this difference lies in the
coroot image and dies under `latticeProjection_sc`. The geometric
conjugation description and transitivity in
`algebraicFundamentalGroupComparison` identify the remaining terms in the
fixed presentation of the fundamental group. In particular, no conjugator
over the base field is needed.

## Sources

T. Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, `kaletha-covers-2209-14357-v2`, SHA-256 `0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.
