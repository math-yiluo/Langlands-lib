# Restriction and induction at a finite level

Let `I : Iwahori G` be a genuine decomposition of a profinite group, and
`P : I.Level` a compatible open normal subgroup $K$. Let `k` be a field
with `hG : Compact.InvertibleProOrder k G`. The pro-order hypothesis passes
to $G/K$ and the images of both averaging subgroups, so their orders are
units. Write $\bar U,\bar L,\bar V$ for the three image groups, and
$q,q_L$ for the two quotient homomorphisms. `P.levi` is the image $\bar L$,
with $\ker q_L=L\cap K$.

In `Langlands.Parahoric.Coefficients`, `resLevel` and `indLevel` implement
the natural inflation isomorphisms of `resInfl` and `indInfl` for `P.hom`.
`resTransition` and `indTransition` give the same comparisons between two
such levels whenever the finer subgroup is contained in the coarser one.
The inclusion is a hypothesis, with no ordering assumption on the basis
of `I`. Take `P := I.level i` for any member of that basis.

`descendG` and `descendL` use the original vector spaces and factor the
actions through the indicated quotient when the respective kernel acts
trivially. `resOfLevel` and `indOfLevel` compose the inverse descent
identifications with the inflation comparisons. Their `_natural` lemmas
show how the isomorphisms commute with maps of the original modules.

* `resOfLevel_hom_val` and `resOfLevel_inv_val` preserve the vector in the
  ordered image. `avg_level` transports each average to the quotient, so
  `resOfLevel_project` intertwines the maps from the full modules. Explicitly
  `project_level_finite` computes the vector as
  $|\bar U|^{-1}\sum_u u(|\bar V|^{-1}\sum_v v x)$ on `descendG`.
* `indOfLevel_hom_ev` sends a function in the induced image to the one
  taking $q(g)$ to its value at $g$. `indOfLevel_inv_ev` composes with $q$.
  On functions inflated from the finite quotient `standard_level_finite`
  evaluates the standard intertwiner at $g$ by
  $|\bar U|^{-1}\sum_u |\bar V|^{-1}\sum_v f(uvq(g))$.
  This follows from `standard_inflFun` and the finite formula downstairs.

For genuine products, the quotient decomposition of Crisp–Meir–Onn,
*A variant of Harish-Chandra functors*, `crisp-meir-onn-1607-04486-v1`,
Observation 2.2(3), p. 6, gives the setting for the two inflation squares
of Theorem 2.15(5), p. 10, proved here. These comparisons supply the
finite-level reduction used on p. 12 to prove the finite-dimensionality
assertion of Theorem 2.15(6). The nonvanishing assertion of (6) requires
a separate argument. Their setting allows virtual decompositions over the
complex numbers. Compare Dat, *Finitude pour les représentations lisses
des groupes p-adiques*, `dat-math-0607405-v1`, Définition 2.1, p. 4 and
proof of Corollaire 2.6, p. 7, with a pro-$p$ subgroup and $p$ invertible.
Here all factors are averaged over a field of invertible pro-order, with
no splitting hypothesis. The formulas between levels are applications to
the transition homomorphisms of the quotient construction.
