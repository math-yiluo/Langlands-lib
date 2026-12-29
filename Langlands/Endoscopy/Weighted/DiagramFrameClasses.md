# Rational class labels for a Levi inclusion in a twisted diagram

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 152–154, especially (3) and (4), compares the rational classes of two stable Lie classes by inclusion. Here the Lie vectors retain the central term. The construction takes a split-torus Levi in the rebased neutral group and a rational vector of that Levi whose image lies in the diagram orbit. The selection of the particular Levi from the endoscopic datum and the passage to its covering group are separate steps.

## Labels in the neutral group

`LieOrbitRepresentatives.relabel` maps an index of one system to the unique index of a second system whose orbit contains the first representative. Coverage gives existence, separation gives uniqueness, and symmetry of orbit equality gives the two inverse laws. The characterization `relabel_iff` uses membership in the orbit under the specified group.

For a family $V$, twist label $i$ and rebasing $R$, `Family.classEquiv` identifies the rational class quotient based at any rational member of the transported class with the labels `V.S i` from the matching pairs. `finite_classes` holds even for an empty set of labels. In the nonempty case a representative supplies a base point, so `classAt_spec` gives finiteness.

## Inclusion of the smaller Levi

A `Family.Restriction` consists of a connected reductive group $H$, a split subtorus of the neutral group $M_1$, an inclusion $f$ representing its centralizer, and $x$ in the rational Lie algebra of $H$ with $df(x)$ in `orbitAt`. Let $\Omega$ be the separable closure. The type `Classes` indexes the rational $H$-classes in the $H(\Omega)$-orbit of $x$. Its rational representatives `point` come from `lieClassPoint_representatives`.

`Restriction.large` first obtains the full maximal torus centralizer of $df(x)$ from `regularAt`. It applies `leviLieClasses` and identifies the resulting geometric class by `orbitAt_iff`. Thus the images of the smaller representatives cover and separate the rational classes in the diagram orbit. Relabelling yields two equivalences. `equiv` takes values in the matching labels, while `quotientEquiv` takes values in the larger rational class quotient based at any rational point of the orbit. Their `iff` lemmas specify the map in (4) by rational conjugacy to the image under $df$. Finiteness transfers back along `equiv`.
