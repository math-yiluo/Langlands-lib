# Field containment detected by a cyclic norm-kernel character

Let \(L/K\) be a cyclic Galois extension of number fields, let \(E/K\) be
another extension, and let \(\kappa\) be a Hecke character of \(K\) with norm
kernel for \(L\). The theorem `exists_algHom_of_trivial_on_norm` gives a
\(K\)-algebra embedding \(L\to E\) when \(\kappa\) is trivial on the image of
the idele class norm from \(E\).

The proof embeds \(E\) and \(L\) in the compositum of their normal closures
inside an algebraic closure of \(K\). For any automorphism of the compositum
fixing \(E\), Chebotarev supplies a prime at which it is arithmetic Frobenius.
The prime is chosen outside the exceptional set in
`HeckeCharacter.cyclicNormKernelUnramifiedOrder`. The prime below it in \(E\)
has residue degree one because the Frobenius acts as the identity on \(E\).
Unramifiedness then makes the local degree one, so the local norm from that
completion of \(E\) is surjective. Triviality on norms implies that the
finite component of \(\kappa\) is trivial there. The order formula now gives
residue degree one in \(L\), and uniqueness of arithmetic Frobenius at the
unramified prime shows that the automorphism also fixes \(L\). The Galois
correspondence places the image of \(L\) inside the image of \(E\).

This is the cyclic field-containment consequence of norm limitation used in
the proof of Henniart–Herb, §7.3, printed p. 165. The proof here uses
Chebotarev, the local order formula, and the Galois correspondence.
