# The product of the Gauss lines of a character and its inverse

Throughout, \(k\) is a finite field, \(\ell\) is a prime different from
the characteristic of \(k\), and coefficients are in the algebraic
closure \(E\) of \(\mathbf Q_\ell\). Let \(n>0\) be an integer with a
chosen primitive \(n\)-th root of unity in \(k\), let \(\chi\) be a
character of \(\mathbf Z/n\) with values in \(E\), and let \(\psi\) be
an additive character of \(k\) with values in \(E\). The first two
isomorphisms below hold for all \(\chi\) and \(\psi\), trivial ones
included. The last one, `boundedConstructibleGaussProductIso`, takes
the hypotheses `χ ≠ 1` and `ψ ≠ 1`.

Write \(j\) for the inclusion of the punctured line in the affine line
\(A\) over \(k\), \(p\) for the structure morphism of \(A\), \(s=pj\)
for the structure morphism of the punctured line, and \(i_{-1}\) for
the rational point \(-1\) of \(A\) (`fourierNegativeOnePoint`). All
objects are bounded constructible complexes with coefficients in
\(E\); \(\mathcal K_\chi\) is the Kummer line on the punctured line
(`boundedConstructibleKummerLine`), \(\mathcal L_\psi\) is the
Artin–Schreier line on \(A\) (`arithmeticFourierLineTwist`), and
\(G(\chi,\psi)=Rs_!(\mathcal K_\chi\otimes j^*\mathcal L_\psi)[1]\) is
the arithmetic Gauss line on \(\operatorname{Spec} k\)
(`boundedConstructibleGaussLine`).

## The Gauss line as a compact pushforward from the affine line

For all \(\chi\) and \(\psi\), `gaussLineLowerShriekIso` is an
isomorphism
\[
  Rp_!\bigl((j_!(\mathcal K_\chi\otimes j^*\mathcal L_\psi))[1]\bigr)
  \;\simeq\; G(\chi,\psi).
\]
It is the composite of three isomorphisms: \(Rp_!\) commutes with the
shift; \(Rp_!\,j_!\simeq Rs_!\) by composition of compact pushforwards;
and the compact pushforward along \(s\) agrees with its form through
the compactification used in the definition of the Gauss line.

## Twisted compact cohomology of the transform of a Kummer line

The functor `arithmeticFourierTwistedCompactCohomology` is
\(M\mapsto Rp_!(M\otimes\mathcal L_\psi)[1]\). For all \(\chi\) and
\(\psi\), `twistedCompactKummerGaussIso` is an isomorphism
\[
  Rp_!\Bigl(\bigl(j_!\mathcal K_{\chi^{-1}}[1]\otimes
    p^*G(\chi,\psi)\bigr)\otimes\mathcal L_\psi\Bigr)[1]
  \;\simeq\;\bigl(G(\chi^{-1},\psi)\otimes G(\chi,\psi)\bigr)[1].
\]
For the proof, the associativity and symmetry of the tensor product
move \(\mathcal L_\psi\) next to \(j_!\mathcal K_{\chi^{-1}}[1]\). The
tensor product with \(\mathcal L_\psi\) commutes with the shift, and
the projection formula for \(j\) gives
\(j_!\mathcal K_{\chi^{-1}}\otimes\mathcal L_\psi\simeq
j_!(\mathcal K_{\chi^{-1}}\otimes j^*\mathcal L_\psi)\). The projection
formula for \(p\) takes \(p^*G(\chi,\psi)\) out of \(Rp_!\), and
`gaussLineLowerShriekIso` for \(\chi^{-1}\) identifies the remaining
factor with \(G(\chi^{-1},\psi)\).

## The product formula

Assume that \(\chi\) and \(\psi\) are both nontrivial. Then
`boundedConstructibleGaussProductIso` is an isomorphism on
\(\operatorname{Spec} k\)
\[
  G(\chi^{-1},\psi)\otimes G(\chi,\psi)
  \;\simeq\; i_{-1}^*\bigl(j_!\mathcal K_\chi\bigr)\otimes E(-1),
\]
where \(E(-1)\) is the Tate twist
`boundedConstructibleTateTwist ℓ (fourierBase k) (-1) 0`.

For the proof, let \(\mathrm{FT}_\psi\) be the arithmetic Fourier
transform. For nontrivial \(\chi\),
`boundedConstructibleKummerFourierIso` is an isomorphism
\(\mathrm{FT}_\psi(j_!\mathcal K_\chi[1])\simeq
j_!\mathcal K_{\chi^{-1}}[1]\otimes p^*G(\chi,\psi)\). Apply the
twisted compact cohomology functor to both sides. On the right,
`twistedCompactKummerGaussIso` gives the shifted product of the two
Gauss lines. On the left, for nontrivial \(\psi\),
`arithmeticFourierTwistedCompactIso` gives
\(i_{-1}^*(j_!\mathcal K_\chi[1])\otimes E(-1)\); pullback along
\(i_{-1}\) and the tensor product with \(E(-1)\) commute with the
shift, so this is \(\bigl(i_{-1}^*(j_!\mathcal K_\chi)\otimes
E(-1)\bigr)[1]\). The shift by one is fully faithful, and the
isomorphism between the two shifted objects is the image of a unique
isomorphism between the objects themselves.

## Origin

The formula is the sheaf form of the classical identity
\(g(\tilde\chi,\psi)\,g(\tilde\chi^{-1},\psi)=\tilde\chi(-1)\,q\)
for Gauss sums over a field with \(q\) elements. Here \(\tilde\chi\)
is the multiplicative character of \(k^\times\) whose value at \(a\)
is the trace of the geometric Frobenius on the fibre of
\(\mathcal K_\chi\) at \(a\); it is not the value of \(\chi\) at a
residue of \(a\). At \(a=-1\) this trace is \(\chi(m)\), where
\(m\in\mathbf Z/n\) is given by \(\zeta_0^m=(-1)^{(q-1)/n}\) for the
chosen primitive root \(\zeta_0\): Frobenius sends a root \(t\) of
\(t^n=-1\) to \(t^q=(-1)^{(q-1)/n}\,t\), and the multiplier has order
dividing two, so it equals its inverse. The trace of the geometric
Frobenius on \(E(-1)\) is \(q\). This module does not compute these traces. The derivation here
combines the Fourier transform of a Kummer line, Laumon 1987,
Proposition (1.4.3.2)(iii), p. 150, with the evaluation at one point
of the inversion formula, Théorème (1.2.2.1), pp. 141–142, in the form
of `arithmeticFourierTwistedCompactIso`. Laumon's paper does not state
the product formula; its Proposition (1.4.3.2)(i) obtains the rank of
\(G(\chi,\psi)\) from SGA 4½, *Sommes trigonométriques*, (4.3)(i).
