# Closing the Frobenius pullback

`virtualFiniteBaseChange` proves `VirtualFiniteBaseChangeStatement`.
First work over any scheme in characteristic $p$ mapping to the finite
field spectrum. Its $p^r$-power Frobenius fixes that map because the field
has order $p^r$. Use `baseChangeIterateFixedIso` with one iteration.
`relativeFrobeniusIterate_comp_fixedIso` identifies relative Frobenius
followed by this isomorphism with the pullback of genuine Frobenius.

In the prime-local category, follow the isomorphism by the pullback of the
unit. Compatibility of rationalization with composition and base change
gives the formula for the resulting virtual Frobenius. Finally, embed the
finite field into the algebraically closed geometric residue field over the
prime field. This gives a surjective map on spectra, so faithfulness of
rational base change gives injectivity on endomorphisms.
