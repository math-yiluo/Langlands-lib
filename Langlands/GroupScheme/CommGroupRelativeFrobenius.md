# Proof of naturality and the section formula for relative Frobenius

`Langlands.commGroupRelativeFrobenius` proves
`Langlands.CommGroupRelativeFrobeniusStatement p k` for every prime \(p\)
and every field \(k\) of characteristic \(p\).

## The family over a scheme

Take a scheme \(S\) on which \(p\) vanishes and a map \(\varphi:S\to S\)
equal to its absolute Frobenius. The proof first substitutes this equality
so that the scheme pullback is the one in `Scheme.relativeIterateFrobenius`
with exponent one. For each \(X\to S\), this map has second projection
\(X\to S\), hence defines a morphism in `Over S`. The lemma
`Scheme.relativeIterateFrobenius_naturality` makes these maps a natural
transformation from the identity to `Over.pullback` along Frobenius.

Pullback preserves finite products. Thus `Functor.mapGrpNatTrans` lifts
the transformation to group objects, with `Functor.mapGrpIdIso.inv`
identifying the source with the identity functor on group objects.
On underlying schemes this inserts just an identity before relative
Frobenius. Cancelling it and applying `Scheme.relativeIterateFrobenius_fst`
gives absolute Frobenius on the first projection. Restricting to
commutative groups and writing homomorphisms via `Additive.ofMul` gives
the required family. Its naturality follows from that of the lifted
transformation by injectivity of `Additive.toMul`.

## The field map and the section formula

The isomorphism `Scheme.ΓSpecIso` carries the vanishing of \(p\) in \(k\)
to the global sections of \(S=\operatorname{Spec} k\). By
`Scheme.iterateFrobenius_Spec`, the first iterate on \(S\) is induced by
\(c\mapsto c^{p^1}=c^p\). This identifies it with `specBase k k` for the
algebra structure `(frobenius k p).toAlgebra`. Applying the family above
with this base map gives both the naturality square and the projection
identity. Each group inherits the vanishing of \(p\) along its structure
map.

For \(a\in\Gamma(G,\mathcal O_G)\), the successive pullbacks are the
pullback along the composite \(G\xrightarrow{r_G}G^{(p)}\xrightarrow{W_G}G\).
Replace this composite by absolute Frobenius and apply
`Scheme.absoluteFrobenius_app_apply` on the top open to obtain \(a^p\).
This argument uses neither smoothness nor reducedness.

The projection convention and the group homomorphism are those of
Edixhoven, van der Geer and Moonen, *Abelian Varieties*, preliminary
version, printed pp. 3–4, diagrams (1)–(3), and p. 33, example 8.
Literature ID `edixhoven-vandergeer-moonen-abelian-varieties-draft`, PDF
SHA-256 `81e88e484e1e830286ffed93d4636c80e50a1c341ffe19cc198bd856be713b42`.
