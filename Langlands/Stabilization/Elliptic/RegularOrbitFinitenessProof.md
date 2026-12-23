# Strongly regular elliptic orbits meeting adelic compact sets

This module proves `regularOrbitFiniteness : RegularOrbitFinitenessStatement`, the statement of `Langlands/Stabilization/Elliptic/RegularOrbitFiniteness.lean`. For an inner identification `e : InnerIdentification J G` over a number field $F$ and a strongly regular elliptic stable class $z$ of $J$, it says that

1. a point $x \in G(\mathbb A_F)$ lies in the geometric adelic class `adelicLocus F G (e.image z)` exactly when it is conjugate to the image of $z$ at every place (`e.LocallyFrom z x`);
2. for every compact $C \subseteq G(\mathbb A_F)$, finitely many pairs of a stable class $z$ and an adelic conjugacy class above `e.image z` meet $C$, and for every $y$ in the locus the descended orbit map $G_y(\mathbb A_F)\backslash G(\mathbb A_F) \to G(\mathbb A_F)$, $g \mapsto g^{-1} y g$, has compact inverse image of $C$;
3. for every Haar measure $dg$ on $G(\mathbb A_F)$, every family of regular orbital measures over the locus relative to $dg$ and every continuous compactly supported $f$ on $G(\mathbb A_F)$, the descended orbital integrand of $f$ is integrable for the quotient measure.

The source is Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), Proposition 7.1, Corollary 7.3 and Proposition 8.2 (printed pp. 385–391).

## The proof

The proof is one application. The module `Langlands/Stabilization/Elliptic/RegularOrbitFinitenessReduction.lean` proves `regularOrbitFiniteness_of_inputs`, which derives `RegularOrbitFinitenessStatement` from four statements; its paired page describes that deduction. The four statements are proved in the Library:

* `RegularAdelicOrbitClosedStatement` (conjugacy classes in $G(\mathbb A_F)$ of points of the locus are closed) by `regularAdelicOrbitClosed` in `Langlands/Stabilization/Elliptic/RegularAdelicOrbitClosedProof.lean`;
* `StrongClassCompactFinitenessStatement` (finitely many stable classes have geometric adelic class meeting a compact set) by `strongClassCompactFiniteness` in `Langlands/Stabilization/Elliptic/StrongClassCompactFinitenessProof.lean`;
* `AdelicClassCompactFinitenessStatement` (over one stable class, finitely many adelic conjugacy classes meet a compact set) by `adelicClassCompactFiniteness` in `Langlands/Stabilization/Elliptic/AdelicClassCompactFinitenessProof.lean`;
* `LocallyFromAdelicLocusStatement` (local conjugacy at every place implies membership in the geometric adelic class) by `locallyFromAdelicLocus` in `Langlands/Stabilization/Elliptic/LocallyFromAdelicLocusProof.lean`.

`regularOrbitFiniteness` is `regularOrbitFiniteness_of_inputs` applied to these four theorems.
