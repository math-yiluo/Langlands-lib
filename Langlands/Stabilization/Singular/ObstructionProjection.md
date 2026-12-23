# Projection of the transporter obstruction

This is the component group construction of Kottwitz, *Stable trace formula:
elliptic singular terms* (1986), §§4.6, 6.5 and 6.7. Use the reference data of
`InnerTransporter` with connected reductive preimage $I=I_1$ and simply
connected $P=J_{\rm der}$. Write $H=I_0$ for the full centralizer in $J$.

The fixed points of the quotient of dual centres with the lifts in
`RelativeCentre` map to the component group of the fixed points. Their image
is `obstructionGroup`. This uses the lift description of the locally trivial
boundary condition in §4.6. In particular it retains only components admitting
a representative with the stated lifts. In the elliptic setting the bijective
component map in `RelativeRatioStatement` identifies this group with
`kottwitzGroup` under the hypotheses there.

There is a unique isomorphism from the components of the fixed quotient to
the components of the fixed dual centre of $I$ induced by restriction along
$\pi_1(I)\to\pi_1(H)$. The definition `IsComponentComparison` specifies the
map over $J$, its induced isomorphism of Galois modules onto the relative
character module and the resulting map on components. Restricting a character
through this isomorphism to `obstructionGroup` gives (6.5.1).

For the evaluations satisfying `AdelicDualityLaws`, the projected obstruction
and the projected difference invariant exist uniquely on the indicated
representatives. The obstruction is trivial on a representative whose derived
adelic orbit contains a rational point. Moving from one representative to
another in the same geometric class multiplies the obstruction by the
difference invariant as in §6.7. The full adelic orbit criterion in §6.6 is
a separate assertion.
