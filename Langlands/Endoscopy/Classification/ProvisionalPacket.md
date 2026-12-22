# Extracting occurrences from isolated coefficients

`PacketTable.Provisional` assigns a function on local tests to each element of the full component quotient $H$ of the parameter at `x`. We use the full quotient and the normalization of `LocalPackets` (compare AGIKMS, §§1.5 and 1.10, pp. 19–20 and 29–33). The argument of `value` already incorporates the Arthur shift. Thus `normalized` evaluates at the image of $s+s_\psi$ in $H$ and divides by the index of the connected group.

Arthur, *The Endoscopic Classification of Representations*, §7.4, (7.4.16), p. 424, and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4, (8.4.10), p. 241, isolate the provisional character for a fixed component character by choosing tests at the other places. These identities motivate `Isolation`. The cited formulas use their respective packet conventions, and the following hypotheses must be supplied in the full convention used here.

For each character $\chi$ let $d_\chi$ be a positive natural number and $n_{\chi,\pi}$ a finitely supported family of natural counts divisible by $d_\chi$. For every test $f$ assume
$$
d_\chi\sum_{b\in H}\chi(-b) Z(b,f)
=|H|\sum_\pi n_{\chi,\pi}\Theta_\pi(f).
$$
The scalar permits a common multiplicity from the other places. One can take it to be one for an already isolated integral expansion. Neither nonnegativity nor divisibility follows here from Fourier inversion. The labels belong to the supplied spectrum, without a unitarity hypothesis.

`Isolation.packet` gives one occurrence for each triple consisting of a character, a label in its support and a position among the $n_{\chi,\pi}/d_\chi$ copies. A finite enumeration puts these in the occurrence universe of the table. `Assigned` means that there is an equivalence with the assigned packet preserving labels and pairings. In `coefficient_eq` divisibility and cancellation remove the scalar. Summing over positions and then labels gives the resulting coefficients. Orthogonality of the additive characters at $c-b$ reconstructs $Z(c,f)$ in `sum_eq`, and `distribution` adds the shift and index factor. These deductions use no injectivity of either projection from the occurrence set. They leave the global isolation identity and compatibility with the assigned table as separate inputs.
