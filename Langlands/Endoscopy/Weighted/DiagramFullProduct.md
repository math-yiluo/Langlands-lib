# Combining the two inversion products

The [parameter reduction](DiagramReduction.md) uses the symmetric rows
on which the dual norm is nontrivial. The remaining rows enter the
comparison of Mœglin–Waldspurger I.6.3(13) through the [oriented
embeddings](DiagramOrientation.md). `full_product` puts both contributions
in a single product over the diagram's inversion set for each Galois
element.

`copy` selects the original embedding on a symmetric row and the positive
copy on an asymmetric row. Thus `fullData` raises the [lift](DiagramOuterLift.md)
$t$ to the specified integer power, replacing $t$ by $t/z$ on an asymmetric
embedding whose opposite is positive. Here $z$ is the root norm. On the
support `fullData_on` identifies this datum with the original lift under
the dual cycle hypothesis. Off the support `fullData_off` moves the
power from the coroot to its argument and uses the description of the
positive coroot.

For `outer_product` the map forgetting the copy gives a bijection from
positive roots with negative transport sign to the inverted places off
the support. Indeed `attachOutside` reconstructs the selected copy. An
inverted place on a symmetric row already lies in the positive gauge,
and on an asymmetric row the chosen copy is always positive. The two
inversion tests agree by `outside_inverts`. Reindexing along this
bijection and extending by ones on the support proves `outer_product`.
Multiplicativity then gives `full_product` since the two data are
supported on complementary subsets.
