# Computing the two terms on regular masses

`Twisted.twistedRows` proves [the regular row formula](TwistedRows.md)
for each point $p$ regular in both spaces. It uses `Weighted.SourceStabilityLaws` to put
the normalized regular mass in the regular subspace and hence in the
geometric subspace. The image condition of `Weighted.LeviTransfers` gives
a tuple of stable distributions transferring to the mass.

For any such tuple $d$, write $T$ for the sum of ordinary distribution
transfers and $S$ for the weighted sum. The lemma `transfer_value`
computes the endoscopic term on the mass $e_p=Td$. In
`Weighted.endoscopicIntegral` the chosen section $r$ of $T$ onto its
range lifts $Td$ back to
$r(Td)$. The difference $r(Td)-d$ lies in the kernel of $T$. By the
descent condition it lies in the kernel of $S$ too. Applying the
defining equality of the linear extension from the range gives $Sd$
for the endoscopic term.

For the ordinary term, specialize the measured agreement criterion in
`Weighted.LocalRowsLaws` to the invariant integral itself. Reflexivity
then gives its value on any compact representative $f$ as the uncorrected
row minus the proper Levi sum.
`Geometry.Compatible` identifies the uncorrected row here with the
neutral quotient integral. Subtracting this expression from $Sd$
gives the positive sign of the lower sum in

$$
 \operatorname{regularRow}([f])(p)
 = (Sd)([f])-J_M^G(p,\omega,f)
   +\sum_{\tilde M\subseteq\tilde L\subsetneq\tilde G} I_M^L(e_p,\omega,\phi_L^G(f)).
$$

The argument needs the transfer kernel inclusion and agreement with the
equisingular integral. It uses no equality of the two invariant rows.
