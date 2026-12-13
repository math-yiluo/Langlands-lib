# Restriction of the twisted intertwiner to the Harish-Chandra module

`ClozelHarishChandraStatement` treats a finite-dimensional or an irreducible
unitary Hilbert representation on the complex matrix group. If the twist
preserves the maximal compact, the representation is admissible, admits a
Harish-Chandra module of finite length in the irreducible case, and every
bounded twisted intertwiner restricts to that module's vector space.

This combines the admissibility and irreducibility comparisons of Wallach,
*Real Reductive Groups I* (1988), 3.4.10–11, printed pp. 85–86, with
`harishChandraModuleExists`. Restriction follows because admissibility
identifies the Harish-Chandra space with the compact-finite vectors and
the twist preserves the compact. These are the module hypotheses for the
Lefschetz trace in `TwistedEulerPoincareFunctionStatement`.
