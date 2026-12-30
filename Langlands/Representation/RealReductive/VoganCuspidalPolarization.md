# Cuspidal induction in the split-first chamber

The comparison in Vogan, *Representations of Real Reductive Lie Groups*
(1981), Definition 6.6.11 and Lemma 6.6.12 on pp. 418–419 and Theorem
6.6.15 on pp. 420–421, starts on the real parabolic side with a module
induced from the zero Levi and the split exponent. Given a cuspidal
presentation, the specified split component and a split exponent of the
character datum, `splitFirst_value` takes a derived value for the cuspidal
map to the same output in the split-first chamber. The calculation uses
the Library's pullback presentation and `CartanSource.derived_iff`.

`splitFirstFunctional` extends the chamber Lie character to the ambient
vector space by a linear retraction. Its values on the chamber are fixed
by the Cartan projection. In particular it vanishes on the positive root
sum. On the real parabolic its value is the value on the included
zero-Levi projection plus the normalized shift. This identity follows by
testing the zero Levi, split and nilradical directions separately and using
`splitFirst_weight_split`. On the included Borel, removal of the
nilradical leaves the local Cartan projection. Its value is the compact
input weight by `splitFirst_weight_inclusion`. Combining the two identities
on the pullback proves `splitFirst_inputWeight`.

To check the differential on the compact Cartan, take the scalar matrix
coefficient of the cuspidal input using the vector of coordinate one.
`splitFirst_character` identifies this coefficient with the polarization
character after changing compact coordinates. Continuity follows from the
module condition. A compact Cartan curve lifts with its velocity through
the Cartan source. Applying the derivative condition of the cuspidal input
and the weight identity gives `splitFirst_differential`. The line
coordinate now intertwines both actions, and `splitFirst_degree` supplies
the degree for transport of the derived value.
