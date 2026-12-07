# Homomorphisms of abelian varieties over a field

`Langlands.AbelianVariety.Hom A B` is the group of homomorphisms over the ground field in Tate's *Endomorphisms of abelian varieties over finite fields*, §1, p. 134 (PDF p. 1), source `tate-1966-endomorphisms-abelian-varieties`. Its addition is pointwise addition using the group law of the target.

`commGroupScheme` uses the commutativity of a group object satisfying the WeilConjectures predicate `IsAbelianVariety`. It retains the group law of that object over `Spec k`. The Hom group then comes from `Langlands.CommGroupScheme`. `Hom.overHom` recovers the morphism over `Spec k` with its compatibility with unit and multiplication.
