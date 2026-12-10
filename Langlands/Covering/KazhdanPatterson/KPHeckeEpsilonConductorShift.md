# The Tate epsilon shift and the selected-place Haar scale

Let \(K\) be a number field and let \(\psi\) be a global additive
character trivial on \(K\). Use its supplied local components and
self-dual measures for the Tate epsilon factors, and choose a finite
set \(S\) containing the support of the finite additive conductor.
Write \(E_S(s)\) for the product of the finite epsilon factors of a Hecke
character \(\chi\) at \(v\in S\) and the archimedean epsilon factors from
independently supplied real and complex character data. Choosing those
data to present the infinite components of \(\chi\) gives the partial
Tate epsilon product of \(\chi\).
`KPHeckeEpsilonConductorShiftStatement` gives
\[
E_S(s+1)\, b_K^2 \prod_{v\in S} q_v^{f_v(\chi)}=E_S(s).
\]
Here \(q_v\) is the residue cardinality, \(f_v(\chi)\) is the
multiplicative conductor exponent, and \(b_K\) is the covolume of the
integer lattice with real Lebesgue and twice complex Lebesgue measure.
When \(S\) also contains the places where \(\chi\) is ramified, the
conductor product includes every nontrivial local contribution.

The proof uses the exponential dependence of the finite epsilon factor
on the spectral parameter. The self-dual lattice-mass relation identifies
the additive part of the unit shift with the inverse square of the
trivial epsilon factor at zero. The finite multiplicative contribution
is \(q_v^{-f_v(\chi)}\). At real and complex places the same inverse
square follows from the power of the additive scale in the archimedean
epsilon formula. Multiplying the local identities and applying
`heckeTrivialEpsilonCovolume` identifies the product of trivial epsilon
factors at zero with \(b_K\).
