# Compact cohomology of the Fourier transform twisted by an additive character

Throughout, \(k\) is a finite field, \(\ell\) is a prime different from
the characteristic of \(k\), and \(\psi\) is an additive character of
\(k\) with values in the algebraic closure \(E\) of \(\mathbf Q_\ell\).
The geometric statements about the affine plane hold for every field
\(k\) and need no character. The support calculation and the final
isomorphism require \(\psi\) to be nontrivial, and
`arithmeticFourierTwistedCompactIso` takes the hypothesis `ψ ≠ 1`.

The map of affine planes \((x,y)\mapsto(y,x+1)\) is Cartesian over
translation by one on the affine line. Pullback along the map takes
the standard pairing \(xy\) to \(xy+y\). The fibre of the translation
at the origin is the rational point \(-1\).

The tensor-addition formula for the Artin–Schreier line gives
\(\mathcal L_\psi(xy)\otimes\mathcal L_\psi(y)
\simeq\mathcal L_\psi(y(x+1))\). For nontrivial \(\psi\),
compact-support base change and the constant Fourier formula identify
the shifted integral in \(y\) with the extension from \(-1\) of
\(E(-1)[-1]\).

Write \(p\) for the structure map of the affine line,
\(i_{-1}\) for the rational point \(-1\), and
\(\mathrm{FT}_\psi\) for the arithmetic Fourier transform on bounded
constructible complexes. For nontrivial \(\psi\) and every bounded
constructible complex \(K\) on the affine line over \(k\),
`arithmeticFourierTwistedCompactIso` is an isomorphism over
\(\operatorname{Spec} k\)
\[
  Rp_!\bigl(\mathrm{FT}_\psi(K)\otimes\mathcal L_\psi\bigr)[1]
  \;\simeq\; i_{-1}^*K\otimes E(-1).
\]
The functor on the left is `arithmeticFourierTwistedCompactCohomology`.
For the proof, apply the projection formula to move the twisting line
inside the Fourier integral. Composition of compact pushforwards
permits integration in \(y\) before \(x\). Two applications of the
projection formula then restrict \(K\) to \(-1\), and the remaining
shift by one gives \(i_{-1}^*K\otimes E(-1)\).

The isomorphism is the rank-one evaluation at the point \(+1\) of the
inversion formula of Laumon 1987, Théorème (1.2.2.1), pp. 141–142:
the second transform evaluated at \(+1\) has kernel
\(\mathcal L_\psi(y)\) and computes the input at \(-1\) with a Tate
twist. The translated constant formula is its compact-support step,
Proposition (1.2.2.2), pp. 142–143. Nontriviality of the additive
character is the standing assumption of §0.2 of that paper.
