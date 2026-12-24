# Unramified extensions containing a quotient field

For a finite unramified quotient $\pi$ of the absolute Galois group of a
local field $F$, `Q.Covers π` means that the finite unramified Galois
extension $Q.K$ contains the fixed field of $\ker\pi$ in the chosen
separable closure.

`exists_covering` provides such a field of degree divisible by any prescribed
positive integer $m$. Indeed, the kernel is open and closed. Its fixed field
is finite dimensional by infinite Galois theory and Galois by normality.
The kernel contains inertia, so the field lies in the inertia fixed field.
The compositum with the unramified field of degree $m$ remains in that
fixed field and is a finite unramified Galois extension by
`finiteUnramifiedMaximality`. The degree divisibility follows from the tower
formula.

`frobeniusLift` extends the finite arithmetic Frobenius to the separable
closure. `Covers.proj_eq` shows that two absolute automorphisms agreeing on
the extension have the same projection to the quotient, since their quotient
fixes the field of the kernel. Each automorphism of the extension is a
nonnegative power of the finite Frobenius. Applying the projection lemma
to the corresponding power of its lift proves `Covers.powers`, which gives
a single exponent valid both on the extension and in the quotient. This is
the group-theoretic condition used in `UnramifiedSeries`.
