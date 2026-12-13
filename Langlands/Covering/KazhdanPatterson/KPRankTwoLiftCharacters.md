# Determining the genuine local component in rank two

The two implications here are internal consequences of the good regular
support criterion, the local character theorem and the Library's
rank-two centre and character formulas. They apply in characteristic zero
for twist zero, with either convention for the Hilbert pairing.

## Removing the central factor

`rankTwo_good_regular_power` uses `KPGoodRegularSupportStatement` to
write the projection of a good regular element as $p(z)x^n$ with $z$
central in the cover. By `rankTwo_untwisted_diagonal` the torus law is
available. Apply `cover_mem_center_iff_scalar_power` using skew symmetry
and the radical of the Hilbert pairing. The scalar exponent
$r-1+2rc$ equals one, so $p(z)$ is a scalar with entry $b^n$. Since
$bI$ commutes with $x$, the projection is $((bI)x)^n$.

## Local injectivity

`rankTwo_equiv_of_characterLifts` assumes `KPGoodRegularSupportStatement`
and `KPCharacterLocalIntegrabilityStatement`. Take two lifts for one
splitting topology and one faithful coefficient character, and an
equivalence between their linear representations. Take the two densities
given by the local character theorem and a Haar measure on the cover.
Almost every element projects to a regular semisimple element by
`ae_regularSemisimple_projection`.

* At a good such element $g$, write $p(g)=x^n$ as above. Use the first
  lifting relation to choose the linear character values on the entire
  power fibre. Equivariance transfers those same values to the second
  linear representation. Thus `IsKPCharacterLift.hasCharacterValue_star`
  supplies one common value at $x^*$. The ratio $g(x^*)^{-1}$ lies in
  the kernel. Translating by its scalar action on each representation
  and using uniqueness of local character values identifies the two
  densities at $g$.
* At a regular element which is not good, both values vanish by
  `hasCharacterValue_eq_zero_of_not_good`.

Integration against each Schwartz–Bruhat test function now gives equal
distribution characters. `CharacterSeparation.nonempty_equiv_of_distribution_eq`
supplies the equivalence on the cover. The proof uses no compatibility
condition for central characters beyond the common kernel action.
