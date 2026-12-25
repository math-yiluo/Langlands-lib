# Determinants on the two quotients

`Langlands.Endoscopy.Tempered.radicalDensity` proves `RadicalDensityStatement`.
Reflexivity allows $B_z$ to descend in both arguments to $U/j(P)$. Fix a
basis of this quotient and write $D(z)$ for the determinant of the induced
form. Its entries are continuous by evaluation on fixed lifts of the basis,
so $D$ is continuous. The kernel hypothesis at $x$ makes the induced form
nondegenerate there, hence $D(x)\ne 0$.

For compatible automorphisms let $Q$ be induced by $A$ on this quotient.
Taking determinants in the change of form gives
$(\det Q)^2D(Tz)=D(z)$. Since $\det A=\det S\det Q$, this yields
$$
 (\det A)^2 D(Tz)=(\det S)^2 D(z).
$$
Apply the same argument to the constant form $\beta$ on the quotient by
$i(V)$. Cancelling its nonzero determinant gives $(\det A)^2=(\det T)^2$.

Take $w(z)=\sqrt{|D(z)|_F}$ with the residue-normalized absolute value.
It is continuous even where $D$ vanishes. Identifying this absolute value
on units with `distribHaarChar`, the determinant identities prove equality
of the squares in the required transformation law. Both sides are
nonnegative, so the asserted equality follows.
