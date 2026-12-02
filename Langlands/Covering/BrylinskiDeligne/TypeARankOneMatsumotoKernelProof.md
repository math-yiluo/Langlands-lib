# The rank-one Steinberg kernel as the symplectic symbol group

The theorem `Langlands.Covering.BrylinskiDeligne.typeARankOneMatsumotoKernel`
proves `Langlands.Covering.BrylinskiDeligne.TypeARankOneMatsumotoKernelStatement`.
For every field \(F\), the kernel of `typeASteinbergProjection 1 F` is
central, and `SymplecticSteinbergK2.sl2KernelEquiv F` is a multiplicative
equivalence from `SymplecticSteinbergK2 F` onto it sending each symbol
\(c(a,b)\) to the torus defect at the simple root \((0,1)\).

The matrix projection factors through the torus-defect quotient, whose
comparison with \(\mathrm{SL}_2(F)\) is injective by
`typeARankOneSteinbergPresentation`. The two kernels therefore coincide.
This identifies the central subgroup given by `steinbergRankOneCentrality`
with the matrix kernel and transports the surjection
`SteinbergGroup.rankOneTorusKernelMap` that evaluates symbols in positive
torus defects.

The reverse homomorphism `SymplecticSteinbergK2.fromSL2Kernel` takes the
coefficient of the lift to Matsumoto's extension for the universal
Steinberg cocycle. It takes each positive torus defect back to its
symbol, so its composite with the surjection is the identity on
generators and hence everywhere. Surjectivity gives the other inverse
identity. The equivalence uses these two homomorphisms. The required
normalization follows because `Fin 1` has a single element, so the set of
simple roots consists of \((0,1)\). The construction works over every field,
including finite fields and fields of characteristic two.

The proof implements the rank-one recovery of the kernel in
H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes
semi-simples déployés* (1969), Corollary 5.11, printed pp. 30–31
(PDF pp. 31–32). It uses the torus identities behind Proposition 5.5,
printed pp. 26–28 (PDF pp. 27–29), and the factor of Corollary 5.12(a)
with the torus normalization on printed p. 31 (PDF p. 32).
Source ID `matsumoto-1969-sous-groupes-arithmetiques`,
SHA-256 `4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.

The kernel comparison uses the rank-one presentation of
R. Steinberg, *Lectures on Chevalley Groups* (2016), Chapter 6,
Theorem 8(b), printed p. 43 (PDF p. 56), with proof on printed p. 45
(PDF p. 58). The conjugation identity underlying centrality is
Lemma 37(d), printed p. 44 (PDF p. 57).
Source ID `steinberg-2016-lectures-chevalley-groups`,
SHA-256 `e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.
