# Reduction of ordinary kernel invariance and the factor formula

`ordinaryChange_of` proves `OrdinaryChangeStatement` assuming `WeilRootChangeStatement`, `RelativeValueUniqueStatement` and `OrdinaryRationalImagesStatement`. It uses `kernelChange` from `ChangeProof` for the analytic change of data. The two conclusions concern the equivalence of the ordinary comparisons and the change of the factor for every pair of linear equivalences satisfying the character pairing equations.

For the latter, apply `delta_change` directly at any image pair. The argument there compares relative values with arbitrary diagram witnesses and gives the multiplier $\gamma_{P'}\gamma_Q/(\gamma_P\gamma_{Q'})$.

For the equivalence, `ordinaryComparison_change` proves one implication. Fix a row $y$ and regular column $z$. The existence of a system of representatives is independent of Fourier data and follows at $(y,z)$ from the old comparison. For the equality take any such system.

* If there is some rational image in the quasi-split group $S$, the rational images statement characterizes rows by `ImageAt` and gives the same target for each member of the stable class of $y$. Choose the change maps $\tau,\sigma$ on $G,H$ by the kernel change statement. By `imageAt_change`, $\sigma y$ is again a row. The image relation in $G$ is preserved by `delta_change` and reflected by applying it to the inverse maps, whose pairing equations follow from `pairing_change_symm`. The old equality at $(\sigma y,z)$ now gives the desired one by `ordinaryAt_change`. In particular, the argument applies when the original row has no image in $G$.
* If there is no rational image in $S$ anywhere, use `ordinaryAt_of_no_image` directly at the original row.

Interchanging the triples of compatible data proves the converse. The alternatives above separate the use of a rational image in $S$ from any assumption of a nonempty fibre in $G$.
