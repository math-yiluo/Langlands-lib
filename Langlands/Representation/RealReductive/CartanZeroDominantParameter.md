# Dominant parameters on the zero Cartan

Let \(R\) be a real reductive group of inner type and let \(\mathfrak h\) be a
Cartan subalgebra. `liftZeroCartanPositiveSystem` lifts a finite system on the
zero Cartan \(\mathfrak h_0\) by precomposing its roots with the Cartan
projection. The root correspondence in `CartanZeroRoots` shows that this lift
preserves the positive system axioms. Restriction then recovers the original
finite system on \(\mathfrak h_0\).

For two positive systems \(P\) and \(Q\), the difference \(\rho_Q-\rho_P\)
equals the sum of the roots in \(Q\setminus P\).
`rhoFunctional_sub_eq_sum_sdiff` obtains this identity from the product
identity in `RhoCoverWeylTranslate` applied to the additive group of forms
written multiplicatively. The theorems in `CartanRootCharacterExponential`
then give the value of the corresponding shift character at the Cartan
exponential.

Assume connected real points and a \(\theta\)-stable Cartan. For a genuine
character on the \(\rho\)-cover attached to \(P\) with differential \(\lambda\),
`CartanZeroCoverParameter` realizes the restriction of \(\lambda-\rho_P\) as
an analytically integral form. Multiplying its character by the restricted
shift character from \(Q\) to \(P\) adds the restriction of \(\rho_P-\rho_Q\).
Thus the restriction of \(\lambda-\rho_Q\) is analytically integral as well.

If \(\mathfrak h\) is elliptic, `CartanZeroReductive` makes \(\mathfrak h_0\) a
compact Cartan. `CompactCartanDominantParameter` supplies a regular element
whose positive roots make \(\lambda|_{\mathfrak h_0}\) dominant.
`exists_dominant_zeroCartan_of_isRhoCoverDifferential` lifts this positive
system, compares the half sums by restriction, and applies the shift identity
to obtain the analytic integrality condition for the chosen system. This
constructs the positive system and the shifted integral parameter used in
Knapp, *Representation Theory of Semisimple Groups* (1986), §XII.7, p. 460.
