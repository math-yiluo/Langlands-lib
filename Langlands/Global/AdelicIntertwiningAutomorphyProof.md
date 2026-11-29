# Uniform automorphy of regular adelic intertwining integrals

`Langlands.Global.intertwiningUniformAutomorphy` proves
`IntertwiningUniformAutomorphyStatement.{u}`. The data include a connected
reductive group over a number field, parabolics `P = MU` and `Q = M'V` with
Weyl-conjugate Levis, a common maximal Iwasawa compact, and an automorphic
inducing function `φ`. For every sufficiently regular parameter `λ`,
`IsIwasawaCompact.intertwiningOperator` gives an automorphic function
`M(w, λ)φ` on `V(𝔸)M'(F) \ G(𝔸)`. A single ideal of finite codimension
in the center of the complex enveloping algebra annihilates every infinite
slice for all such parameters. [Statement](AdelicIntertwiningAutomorphyStatement.md)

## Proof

The theorem applies `intertwiningUniformAutomorphyReduction` to
`intertwiningSmoothSlices` and `intertwiningUniformCenterIdeal`. The former
uses a common growth exponent for derivatives of `φ` to justify
differentiation under the integral in the infinite variable.
[Smooth-slices proof](AdelicIntertwiningSmoothSlicesProof.md)

The latter constructs the ambient ideal using finite parabolic center
restriction and the character shifts for normalized Levi restrictions.
The transfer of the center action through the integral gives annihilation
on the smooth output slices.
[Center-ideal proof](AdelicIntertwiningUniformCenterIdealProof.md)

The reduction takes the maximum of the thresholds for smoothness, center
annihilation, moderate growth, absolute convergence, and integrability.
Changes of variables in the integral and invariance of the target height
factor give left invariance under `V(𝔸)M'(F)`. Local integrable majorants give
continuity, and compact equivariance gives a finite level and finiteness
under the infinite part of the compact subgroup. The reduction uses the
same ideal for the center-finiteness condition in `IsAutomorphicFunctionOn`
and for the uniform annihilation assertion.
[Automorphy reduction](AdelicIntertwiningAutomorphyReduction.md)

The automorphy conclusion is that of Mœglin–Waldspurger, *Spectral
Decomposition and Eisenstein Series*, II.1.6, Proposition (i), pp. 87–88,
in the conventions of the adelic intertwining operator. The uniform
center-ideal clause is the one used in Bernstein–Lapid, *On the meromorphic
continuation of Eisenstein series*, in the proof of the Lemma in §8.2,
p. 222, using the normalized restriction formula (6.5), p. 201.
