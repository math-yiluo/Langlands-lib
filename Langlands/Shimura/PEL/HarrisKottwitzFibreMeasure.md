# From a parametrization of regular fibres to covolumes

For one Hecke label whose entire double coset belongs to the regular
support, `regularFibreParameters` is the product of the ambient Hasse
kernel, the relative Hasse kernel of the rational centralizer and the
supported level orbits. These are the two multiplicities and the orbit
set in the finite-covolume count of `HarrisKottwitzRegularPointCount`.

`regularTrace_of_fibreEquiv` assumes that the geometric fixed-point set is
finite and that each fibre of the regular index admits an equivalence
with these parameters. Both assumptions concern this single label.
With the Haar normalizations of the count it deduces the normalized
trace identity, finite support of the orbital summands and finiteness of
each supported orbit set.

Indeed, the trivial classes in both Hasse kernels embed each orbit set
in the corresponding fixed-point fibre. Hence the orbit sets are finite,
and they are empty outside the finite image of the index. Apply
`term_eq_card_levelOrbits` to express each orbital summand as an orbit
cardinality times the relative multiplicity and the rational character.
The product formula `Nat.card_prod` and the fibre equivalences then
identify `fixedPointSum_eq_fibreCard` with the sum of these terms times
the ambient multiplicity. This argument needs no separate assumption
on finiteness of the Hasse kernels.
