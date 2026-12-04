# The comparison unit on analytically connected trivializations

Let \(X\) be a scheme locally of finite type over \(\operatorname{Spec}\mathbf C\),
let \(R\) be a commutative ring, and let \(F\) be a sheaf of \(R\)-modules on
the small étale site of \(X\). The comparison unit is the unit
\(F\to \pi_*\pi^*F\) of the adjunction between the classical inverse image
`inverseImage` and the classical direct image `directImage`;
`unitOnSections X R F V` is its value on sections over an étale object
\(V\to X\).

## Declarations

* `unit_app_surjective_of_connected_trivialization` assumes that \(V\) is an
  étale object whose complex point space \(V(\mathbf C)\) is connected, that
  \(V\) carries a lift `v` of a complex point `x` of \(X\), that \(M\) is a
  finite \(R\)-module, and that `e` is an isomorphism between the restriction
  of \(F\) to \(V\) and the étale constant sheaf with value \(M\). It concludes
  that `unitOnSections X R F V` is surjective.
* `HasConnectedFiniteTrivializations X R F` is the proposition that every
  étale neighborhood \(U\) of every complex point `x` of \(X\), with a chosen
  lift `z` of `x` to \(U\), is refined by such a neighborhood: an étale
  morphism \(f\colon V\to U\) over \(X\) with a lift `v` of `x` to \(V\)
  mapping to `z`, connected \(V(\mathbf C)\), a finite \(R\)-module \(M\),
  and an isomorphism of the restriction of \(F\) to \(V\) with the étale
  constant sheaf with value \(M\).
* `isIso_unit_of_connected_trivializations` assumes
  `HasConnectedFiniteTrivializations X R F` and concludes that the comparison
  unit at \(F\) is an isomorphism.

## Proof

Write \(\mathbf 1_V\) for the identity étale object of \(V\). A module element
gives a section of the étale constant sheaf on \(\mathbf 1_V\) (the private
map `constantSection`). This map is injective: at the étale point of \(V\)
defined by the lift `v`, the fiber of the constant presheaf is \(M\)
(`presheafFiberConstIso` of the pinned Weil conjectures library) and
sheafification is an isomorphism on fibers. Composing with `e` and with the
identification of sections of the restriction over \(\mathbf 1_V\) with
sections of \(F\) over \(V\) gives an injection \(k\colon M\to F(V)\).

Write \(a\colon F(V)\to(\pi_*\pi^*F)(V)\) for the unit on sections. It is
injective because the unit is a monomorphism
(`unit_app_mono`) and evaluation of sheaves preserves monomorphisms. On the
other side, `sectionsOnEtaleObjectIso` identifies sections of
\(\pi_*\pi^*F\) over \(V\) with ordinary global sections of the restriction
of \(\pi^*F\) to \(V(\mathbf C)\). By `inverseImageRestrictionIso`, the
isomorphism `e` and `inverseImageConstantSheafIso`, that restriction is the
ordinary constant sheaf with value \(M\), and since \(V(\mathbf C)\) is
connected its global sections are \(M\)
(`TopCat.connectedConstantSectionsIso`). This gives an isomorphism
\(j\) from sections of \(\pi_*\pi^*F\) over \(V\) to \(M\).

The composite \(h=j\circ a\circ k\colon M\to M\) is an injective
endomorphism of a finite module, hence bijective. Then \(j\circ a\) has the
section \(k\circ h^{-1}\), since \(j\circ a\circ k\circ h^{-1}=h\circ
h^{-1}\) is the identity. Hence \(j\circ a\) is an epimorphism, and so is
\(a=j^{-1}\circ(j\circ a)\). An epimorphism of modules is surjective.

For `isIso_unit_of_connected_trivializations`, let \(s\) be a section of
\(\pi_*\pi^*F\) over a pointed étale neighborhood \(U\) of a complex point.
The hypothesis supplies a pointed refinement \(V\), and the restriction of
\(s\) to \(V\) lifts to a section of \(F\) over \(V\) by the first result.
This is the hypothesis of `isIso_unit_of_local_lift`, which detects
invertibility of the unit on the complex geometric stalks.

## Source

The reduction of the degree-zero comparison to connectedness of complex
points follows the discussion of the case \(i=0\) of Theorem 3.12 in
J. S. Milne, *Étale Cohomology* (1980), III §3, before Lemma 3.14, printed
p. 118 (PDF p. 132, `milne-1980-etale-cohomology`). There the case of a
finite constant coefficient group is reduced to comparing the numbers of
connected components in the classical and Zariski topologies. The module
here does not prove that \(V(\mathbf C)\) is connected; this is a hypothesis.

The evaluation on the identity étale object uses `identityEtaleObject`. [Cohomology of an étale object](EtaleObjectCohomology.md)
