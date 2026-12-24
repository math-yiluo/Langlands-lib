# Finite-dimensional parahoric functors

`FD G` is the full subcategory of `SmoothRep` over $\mathbb C$ on
finite-dimensional objects. In the setting of profinite groups and
`Pair.IsProduct`, `fdInd` and `fdRes` act by the same objects and maps as
`ind` and `res`. The comparison lemmas `fdInd_obj`, `fdInd_map`,
`fdRes_obj` and `fdRes_map` are definitional. This gives the
finite-dimensional form of the functors of Crisp–Meir–Onn, Definition 2.7,
and Dat, §2.5 and Corollary 2.6, in the model of `Functors`.

Restriction is finite-dimensional by its image description. For induction,
`ind_generated` proves that $R I M$ generates $I M$ as a $G$-representation.
Indeed any invariant subspace containing $R I M$ has an equivariant
retraction by compact semisimplicity. The resulting projection acts as the
identity on $R I M$, hence is itself the identity by `res_ext`. Now $R I M$
is finite-dimensional by `rightCounit_bijective` for finite-dimensional
$M$. The span of the $G$-orbits of a finite basis is finite-dimensional,
since smooth vectors have finite orbits under a compact group. Thus it is a
finite-dimensional invariant subspace containing $R I M$, proving
`ind_finite_of_product`. No choice of a level enters this proof.

`fdLeftAdj` and `fdRightAdj` use the original units, counits and triangle
identities in the full subcategories. `fdUnitIso` has the left unit as its
forward map and the right counit as its inverse. `fdInd_irreducible` and
`fdRes_simple_or_zero` apply the results on the underlying representations.
In the nonzero case `fdCounit_isIso` uses the isomorphism `recoveryIso`
inside the full subcategory. These are the finite-dimensional conclusions
of Crisp–Meir–Onn, Theorems 2.15(2–3) and 2.20(1–3), in the product case.
Compare Dat, Corollary 2.9, whose coefficient hypotheses are replaced here
by the complex compact representation theory used throughout.
