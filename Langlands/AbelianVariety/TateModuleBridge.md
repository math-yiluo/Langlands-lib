# Comparison of geometric Tate modules

`toAbelianScheme` puts the commutative group scheme structure and the smooth,
proper and geometrically connected instances of a vendored abelian variety into
the Library's `AbelianScheme` structure over \(\operatorname{Spec} k\).
`homAbelianSchemeEquiv` is the identity on the common \(\mathbb Z\)-module of
group scheme morphisms.

At \(\operatorname{Spec}\overline{k}\), `tateModuleEquiv` identifies the
Library's prime-adic integral Tate module with `IsAbelianVariety.tateModule`.
It forgets the torsion condition on each coordinate to obtain a geometric
point. Conversely, the annihilation condition in the package gives membership
in the Library's torsion subgroup. The transition maps on both sides are
multiplication by \(\ell\). The scalar actions agree because the residue of an
\(\ell\)-adic integer in \(\mathbb Z/\ell^n\mathbb Z\) is represented by its
natural approximation at level \(n\). `tateModuleEquiv_coordinate` records the
coordinate formula and `tateModuleEquiv_map` checks functoriality by
postcomposition on each coordinate.

`galoisToFundamentalGroup` acts on the geometric fibre functor by precomposition
with the spectrum map of an automorphism of \(\overline{k}/k\). Associativity
gives naturality, and the spectrum map of the inverse gives the inverse on
each fibre. For a prime \(\ell\) nonzero in \(k\),
`abelianSchemeGaloisRepresentation` restricts the Library's finite étale
monodromy along this homomorphism. In `tateModuleEquiv_galois`, a torsion
section is identified with a point of the kernel of multiplication by
\(\ell^n\). Precomposing that kernel point with the spectrum map and
postcomposing with the kernel inclusion gives the package's action on the
ambient geometric point by associativity. The same commutation of
precomposition with postcomposition places the Tate map of a \(k\)-morphism
in `tateModuleHomGal`, as expressed by `tateModuleMap_mem_homGal`.

```text
'Langlands.AbelianVariety.tateModuleEquiv_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.tateModuleEquiv_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.tateModuleMap_mem_homGal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.galoisToFundamentalGroup_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.tateModuleEquiv_galois' depends on axioms: [propext, Classical.choice, Quot.sound]
```
