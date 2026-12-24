# Local factors of the separated generators with Haar normalization

`slicePlaces S` consists of all infinite places and the finite places in $S$. `sliceUnits X` uses the whole group at infinity and the prescribed finite open subgroups $K_p$. Given infinite tests $u_i$ and finite tests $v_p$, `sliceFactors` uses $u_i$ at infinity, $v_p$ on $S$ and the indicator of $K_p$ at every remaining place.

`SliceFactorsStatement` assumes the coverage of compact adelic sets by the prescribed finite subgroups outside finite sets. It gives two conclusions.

* Given $S_0$ and local measures which are Haar on `slicePlaces S₀`, there are `AdelicHaarFactors` for these units and this set agreeing with all the specified Haar measures there. The remaining finite measures give the units mass one.
* For any such Haar data (independently of the specified measures), symmetries and `SliceFamily` above $S_0$, every generator has a `SeparatedTest` presentation at the family's displayed places. The finite factors remain the prescribed ones. The infinite factors belong to the local symmetric test modules and incorporate the scalar relating ambient Haar to product Haar.

This internal normalization step applies adelic Haar factorization to the restricted Hecke comparisons of Arthur, §1.5, Theorem 1.5.2 and (1.5.3)–(1.5.5), and Mok, §2.5, Theorem 2.5.2 and (2.5.1)–(2.5.8). Compatibility of levels controls uniform integrality, while compact coverage reduces openness to finitely many local conditions. The infinite places form a nonempty finite set, so a scalar may be put into a single infinite test.
