# The modular character on an orbit stabilizer

`orbitSectionMeasure` pushes the product of a stabilizer measure and an orbit
measure forward by $(k,x)\mapsto j(k)c(x)$ for a chosen section $c$.
The construction comes from disintegrating along the fibers of the orbit map.

`modularCharacter_stabilizer` assumes that the orbit map has conull range,
its fibers are the left translates by the embedded subgroup, and right
translation induces measure-preserving transformations on the base. For a
nonzero bi-invariant subgroup measure and a nonzero base measure, both
s-finite and finite on compact sets, the ambient modular character is trivial
on this subgroup.

The proof chooses a measurable section. Invariance of its product measure
under right translations follows by changing the base variable and translating
in the subgroup. Left multiplication by subgroup elements preserves the same
measure by left invariance in the first variable. After inversion this gives a
left invariant measure invariant on the right by subgroup elements. The inverse
of a positive orbit rectangle has finite positive mass for both this measure
and ambient Haar measure. Applying the double integral identity for left
invariant measures to the indicator of a right translate of that set shows
that the two measures have the same ratio of translated to original mass.
This ratio is one for subgroup elements, giving the claim.
