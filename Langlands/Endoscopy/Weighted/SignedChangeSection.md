# Changing the chamber of a normalizer section

The boundary calculation for a change of positive representatives leaves
a factor `wordChange` in the torus cochain. For the local reflection
calculations in the reduction of Mœglin–Waldspurger I.6.3(13), one needs
the normalizer interpretation of this factor on both sides of the ratio.

Write $n$ for a section with the signed product law and $j$ for its torus
map. For a chamber element $l$ and an element $g$, set $k=lgl^{-1}$.
`sectionChange` evaluates the residual labels on the torus. With the
change indicated by the negative signs of $l^{-1}$, `Section.intertwine`
proves

$$
n(l)\,l\big(j(\mathrm{sectionChange}(g))n(g)\big)=n(k)\,k(n(l)).
$$

Indeed, `sectionChange_defect` reindexes the two section defects by the
permutation of $l$. At each index the relation $kl=lg$ determines the
fourth sign from the other three. The quotient of the defects gives the
changed label, transported by $l$. The section transports these labels
through its torus map. Finite product induction performs this step inside
the possibly noncommutative normalizer.

For a restriction of the section, `Chamber` requires compatibility of
the changed signs with the common directions, both directly and at their
preimages. `chamber_pull` proves this for an element from the common group.
More generally `group_change` groups the factors by fibre, and the
assumed `Labels` identity transports those products. Thus `inChamber_eq`
identifies the lifted and conjugated word with the original word multiplied
on the left by the torus correction.

Finally `SignedAction.Words.ratio_change` applies the two section formulas,
allowing distinct chamber elements inducing the same change. Multiplicativity
of the labels under division gives the factor for the quotient of signs.
Conjugating the second torus map by the inverse of the original conjugator
puts the two corrections in the same torus. The resulting ratio is exactly
the one occurring in `Words.change_fill`.
