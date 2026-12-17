# Freeness of the Weyl action on a full toral label

For the successive toral reductions in Waldspurger, *Endoscopie et changement de
caractéristique, intégrales orbitales pondérées*, §7.1, pp. 1809–1811,
the leading vector at any one depth can have a nontrivial stabilizer.
`LabelFreenessStatement` gives a criterion using all depths together.

Let $l$ be a list of depths and toral vectors over a field $k$.
`DetectsRoots l` means that for every ambient root $\alpha$ some entry
$(r,Z)$ in $l$ satisfies $Z(\alpha)\ne 0$. Both `ToralSteps` starting with
all roots and `ToralAdmissible` imply this condition. If the order of
the ambient Weyl group is a unit in $k$ and $l$ detects the roots, then
for any root subset $S$ the map $w\mapsto w l$ on `leviWeyl D S` is
injective. The action uses the same $w$ at every depth.

This criterion allows a Weyl correction to be recovered uniquely from
its effect on the list, including over a finite coefficient field.
