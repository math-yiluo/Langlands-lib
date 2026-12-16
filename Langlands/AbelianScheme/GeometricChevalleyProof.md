# The Chevalley dimension formula

`Langlands.AbelianScheme.chevalleyDimensionFormula` proves
[`ChevalleyDimensionFormulaStatement`](GeometricChevalley.md). Let `G` be a
connected quasi-compact commutative group scheme, smooth of relative dimension
`d` over an algebraically closed field `k`. Fix any geometric Chevalley
quotient `q : G → A` and write `K` for its scheme-theoretic kernel.

The proof isolates the dimension calculation in
[`commutativeChevalleyTateRank`](CommutativeChevalleyTateRankProof.md).
Since `q` is smooth and `G` is connected, `smoothConnectedRelativeDimension`
gives a constant relative dimension `δ` for `q`. The abelian variety `A` is
geometrically connected over the one-point space `Spec k`, so `A` is
connected. Applying the same theorem to `A → Spec k` gives its relative
dimension `a`.

By `GroupScheme.kernel_isPullback_scheme`, the map `K → Spec k` is the base
change of `q` along the identity section of `A`. It therefore has relative
dimension `δ`. The structure morphism of `G` is the composite of `q` with
`A → Spec k`, so it is smooth of relative dimension `δ + a`. Since `G` is
nonempty, `GroupScheme.RelativeRoot.relativeDimension_eq` compares this
number with the given dimension and yields `d = δ + a`.

Finally, `commutativeChevalley` supplies a quotient to which this calculation
applies. Its kernel witnesses `HasAffineDimension G δ`. The calculation holds
for every such quotient, with `δ` and `a` quantified separately for each one.

## Relation to the amplitude bound

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.1.4–5
(pp. 111–112), the group is the neutral component of a geometric fibre and
`δ` counts the entire connected affine kernel. At a point where `δ = δ_Z`,
the formula identifies `d − δ_Z` in Proposition 7.3.2 (p. 116) with the
dimension of the abelian quotient. The amplitude inequality itself is outside
the scope of this theorem.

Source `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
