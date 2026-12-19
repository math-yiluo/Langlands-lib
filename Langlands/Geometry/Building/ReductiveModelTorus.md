# A torus of a reductive model with maximally split generic fibre

`ReductiveModelTorusStatement` is the following assertion, for a
nonarchimedean local field \(F\) in universe `u` with ring of integers
\(\mathcal O_F\). Let \(G\) be a group scheme over \(F\) and \(N\) an
integral model of \(G\) over \(\mathcal O_F\) (`LocalFieldIntegralModel F G`)
whose group scheme is reductive (`IsReductive N.group`: smooth and affine
over \(\mathcal O_F\) with connected reductive geometric fibres). Then
there are

- a commutative group scheme \(T\) over \(F\) with a morphism
  `t : T.toGrp ⟶ G` that is a maximally split maximal torus of \(G\)
  (`IsMaximallySplitMaximalTorus` from
  `Langlands.Geometry.Building.KPZeroSubgroups`: a maximal torus of \(G\)
  that contains a maximal split torus of \(G\));
- an integral model `TN` of \(T\) whose group scheme is reductive, that is,
  a torus over \(\mathcal O_F\);
- a morphism of integral models `TN.Hom N t`: a homomorphism of group
  schemes over \(\mathcal O_F\) from `TN.group` to `N.group` whose generic
  fibre is `t`, under the specified identifications of the generic fibres.

In terms of buildings: the hyperspecial point of \(G\) defined by \(N\) lies
in the apartment of the maximal split subtorus of \(T\). This is how
Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §4.3, p. 142, uses a Borel pair \((B,T^*)\) defined over \(F\) whose
torus has this property.

The file states this and does not prove it.

## Source and expected proof

Conrad, *Reductive group schemes* (SGA3 summer school notes, 2014),
Corollary 5.2.14, p. 159: a reductive group over a henselian local ring with
finite residue field is quasi-split and splits over a finite étale
extension. In particular \(N\) has a Borel subgroup \(B\) over
\(\mathcal O_F\). By Conrad's Theorem 3.2.6, p. 94, the maximal tori of \(B\)
form a smooth scheme over \(\mathcal O_F\); the hypothesis there holds for
parabolic subgroups of reductive group schemes, as remarked after the
theorem. The special fibre of \(B\) has a maximal torus over the residue
field (Borel, *Linear algebraic groups*, 2nd ed., 18.2), and by the
henselian property it lifts to a maximal torus \(\mathcal T\) of \(B\) over
\(\mathcal O_F\). This is also a maximal torus of \(N\).

Its generic fibre \(\mathcal T_F\) is a maximal torus contained in the
Borel subgroup \(B_F\) of \(G\), that is, a Levi subgroup of the minimal
parabolic \(F\)-subgroup \(B_F\). By Borel, *Linear algebraic groups*,
Proposition 20.6 (i) and (iii), the largest split subtorus of the centre of
this Levi subgroup, here of \(\mathcal T_F\) itself, is a maximal split
torus of \(G\). (That proposition concerns proper parabolic subgroups; if
\(B_F=G\), then \(G=\mathcal T_F\) is a torus and there is nothing to
prove.) So \(\mathcal T_F\) is maximally split, and one takes \(T\)
the generic fibre, `TN` given by \(\mathcal T\), and the morphism of models
given by the inclusion \(\mathcal T\subseteq N\).
