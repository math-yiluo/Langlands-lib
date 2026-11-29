# Integrality and reciprocity in the adelic special linear cover

The data are a field \(F\), a family of fields \(E_i\) with subrings
\(O_i\), and a ring homomorphism from \(F\) to the restricted product
of the \(E_i\) with respect to the \(O_i\) (the scalar diagonal). At
each place the kernel of the type A Steinberg projection onto
\(\mathrm{SL}_{r+1}(E_i)\) is assumed central, a homomorphism
\(\rho_i\) from that kernel to an abelian group \(A\) is given, and a
homomorphic splitting of the Steinberg pushout cocycle over a level
subgroup \(J_i\) is given. `steinbergAdelicLevelData` normalizes each
local pushout cocycle on its level by that splitting, and
`steinbergAdelicLevelMaps` are the local maps from the rational
Steinberg group in the normalized coordinates.

`steinbergAdelicLevelMaps_eventually_root_mem` states that the local
image of each rational root generator lies in the lifted level at
almost every place. Its hypotheses are:

- \(J_i\) is the integral special linear group of \(O_i\) at almost
  every place;
- a natural number \(e\) with \(a^e=1\) for every \(a\in A\) and with
  nonzero image in \(F\).

The scalar diagonal makes the rational root parameter and the inverse
of \(e\) integral away from finitely many places. Integrality of
\(e^{-1}\) alone would not give the conclusion. At such a place the
level splitting and the Steinberg root lift are two homomorphic lifts of
the integral root subgroup into a central extension whose kernel is
killed by \(e\); dividing the parameter by \(e\) and taking \(e\)-th
powers shows that they agree, which is `steinbergFieldPushoutLevelMap_root_left`.
Both conditions on \(e\) are used: \(e\) kills the coefficient group,
and \(e\) is nonzero in \(F\), hence in each \(E_i\).

`steinbergAdelicIntegralRationalLift` is a homomorphism from
\(\mathrm{SL}_{r+1}(F)\) to the extension of the level-normalized
adelic cocycle whose base component at each place is the scalar
extension of the matrix. In addition to the hypotheses above it assumes:

- bimultiplicative symbols \(H_i\) with
  \(\rho_i\) of each local torus defect at \((a,b)\) equal to
  \(H_i(a,b)^{-1}\);
- the product formula \(\prod_i H_i(a,b)=1\) for rational units
  \(a,b\);
- injectivity of `typeATorusQuotientProjection r F`, the identification
  of the quotient of the rational Steinberg group by its torus defects
  with \(\mathrm{SL}_{r+1}(F)\).

The local maps take each rational torus defect to the inverse local
symbol, so the product formula gives total coefficient one and the
restricted family descends from the rational Steinberg group to
\(\mathrm{SL}_{r+1}(F)\).

Kazhdan and Patterson, *Metaplectic forms*, §0.2, printed pp. 49–50
(PDF pp. 16–17), construct the restricted adelic extension and announce
the rational lift. Their proof is on printed p. 51 (PDF p. 18): they
define the section on the rational Borel subgroup and on permutation
representatives, apply reciprocity, and extend by the Bruhat
decomposition, referring for multiplicativity to §11 of their
reference [33] (Milnor, *Introduction to algebraic K-theory*) or to a
direct verification. The
descent here is a derived realization of that splitting through the
Steinberg presentation; it is not the argument printed there.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
