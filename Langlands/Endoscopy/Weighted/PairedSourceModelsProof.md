# Transport of integral directions and choice of paired families

`LeviDirections.paired` takes the character map $f$ obtained by clearing
the pullback of the isogeny. Its multiplier is the product of the two
lattice indices, which is nonzero by `parameterModulus_pos`. After
rationalization, compatibility of the common action gives equivariance
of $f$. Injectivity of rationalization brings this equality back to the
integral lattices. Precomposing the two invariant functionals with $f$
therefore gives invariant integral functionals on the second lattice.

A rational linear functional vanishes at a vector exactly when the
line spanned by that vector lies in its kernel. Extend each integral
functional to the rational character space and use the nonzero
multiplier to compare vanishing on matched lines. Each second Levi root
has a match in the first Levi. This proves vanishing of the transported
cut and nonvanishing of the transported chamber functional there.
Conversely, if the transported cut vanishes on a second root, match it
first in the whole root system. Its match belongs to the first Levi,
so its line also matches a second Levi root. The original geometric cut
in the definition of the second Levi, evaluated via inverse pullback,
then places the given root in that Levi.

`LeviDirections.chamber` uses the perfect pairing to write the second
functional as a cocharacter. Its invariance yields the chamber for the
trivial induction. `StableLieFamily.ModelInputs.exists_family` applies
`RootInduction.directions` and `RootInduction.weyl_dvd` at each row,
uses `LocalModelInputs.family` there, and combines the choices into a
family on the given diagram.

Finally `pairedSourceModels` excludes divisibility of the common group
order by the characteristic using the explicit size bound. Both Weyl
orders divide `parameterModulus`, so `pairedPrimeBound_conditions`
excludes divisibility of both. The family construction now applies on
each side with the corresponding frame.
