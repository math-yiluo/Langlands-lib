# Root lifts in Matsumoto’s SL₂ extension

This module constructs the inverse map used in the proof of
`Langlands.Covering.BrylinskiDeligne.TypeARankOneMatsumotoKernelStatement`.
It works with an arbitrary Steinberg cocycle \(c\) over \(F\) and uses
`SteinbergCocycle.sl2CentralTwoCocycle` to form its extension of
\(\mathrm{SL}_2(F)\).

The factor of Corollary 5.12(a) has value one when either argument is
upper unipotent. It also has value one on a lower unipotent matrix
followed by a Weyl matrix, by the inversion and signed multiplier laws.
Consequently the distinguished section respects upper root addition
and Weyl conjugation of upper root elements. Conjugating the upper
section at the Weyl element with unit parameter gives the lower
root section and its addition law.

The negative Weyl word of parameter \(a\) lifts to the section of the
positive Weyl matrix with parameter \(-a^{-1}\). The two Weyl
conjugation formulas give relation (B′) for both root sections.
`SteinbergCocycle.sl2SteinbergLift` evaluates the Steinberg group on
these sections. Its projection sends each generator to its transvection.

With the upper transvection as the positive root, \(h(a)\) has
diagonal entries \(a,a^{-1}\), and \(w(a)\) has lower-left entry
\(-a^{-1}\). The matrix formula for \(\chi\) in Corollary 5.12
gives \(\chi(h(a))=a^{-1}\) and \(\chi(w(a))=-a^{-1}\).
The Weyl words lift to the distinguished section and the factor of
\(w(a)\) followed by \(w(-1)\) is \(c(a,a)\).
The factor on two diagonal matrices is \(c(b,a)^{-1}\), using the
quotient formula for \(c(a,b^2)\) and the bilinearity of that square
symbol. The cocycle identity gives
\(c(a,a)c(b,b)=c(a,b)c(b,a)c(ab,ab)\), so the positive torus defect
maps to the included coefficient \(c(a,b)\).
`SteinbergCocycle.sl2SteinbergKernelMap` restricts the root lift to the
kernel of the matrix projection and takes its coefficient coordinate.
The base coordinate there is one, so multiplication is coefficient
multiplication. `SymplecticSteinbergK2.fromSL2Kernel` uses the universal
cocycle and sends the positive defects to the corresponding symbols.

The section normalization and the factor formula come from
H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
déployés* (1969), printed p. 31 (PDF p. 32), Corollary 5.12(a) and the
preceding paragraph. The computation uses the cocycle laws in
Proposition 5.7, printed pp. 28–29 (PDF pp. 29–30).
Source ID `matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.
