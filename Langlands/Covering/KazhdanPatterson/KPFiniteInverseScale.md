# The finite inverse scale in the selected Haar coordinates

The inverse square of the finite conductor scale in the Hilbert completion
is
\[
\mu(\mathcal O_v)^2\,|n|_v\,q_v^{-a(\chi_v)}.
\]
Here \(\mu\) is the measure in the selected finite completion, \(n\) is the
covering degree, \(q_v\) is the residue cardinality, and \(a(\chi_v)\) is
the conductor of the finite Hecke component in that completion.

The ring isomorphism between the completions is a homeomorphism. It
preserves the normalized discrete valuation, so its map on units identifies
the two principal-unit filtrations. Triviality of the character at each
level is therefore equivalent in the two presentations. This proves
equality of their least triviality levels, which define the conductors.
The same ring isomorphism preserves the residue cardinality and the
residue-normalized absolute value. Finally, the transported measure has
the same mass on the integer ring as \(\mu\) in the selected completion.
Substituting these identities in `kpIntertwiningConductorScale` gives the
inverse square formula.
