# The normalized same-Levi family at a parameter

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3,
pp. 82–83: the normalized operators (2.3.8)
\(R_{P'|P}(\pi_\lambda,\psi_\lambda) = r_{P'|P}(\psi_\lambda)^{-1}
J_{P'|P}(\pi_\lambda)\), meromorphic in \(\lambda\), for \(P, P'\) in
\(\mathcal P(M)\). By Proposition 2.3.1 (p. 83) they are analytic for purely
imaginary \(\lambda\), and \(R_{P'|P}(\pi,\psi) = R_{P'|P}(\pi_0,\psi_0)\).

## Contents

`SameLeviFamily.normalizedValue K S π J r s₀ : SameLeviFamily M (π s₀)` is a
single same-Levi family for the representation `π s₀`, built from

- a family `π : Λ → Representation ℂ M V` of representations indexed by a complex
  normed space `Λ` of parameters,
- same-Levi families `J s` for `π s`,
- scalars `r s Q Q'`, standing for \(r_{Q'|Q}\) at `s`,
- a set `S : Set (LeviParabolic M)` and a subgroup `K` (the compact picture).

If some family `R` satisfies `SameLeviFamily.IsNormalizedValue K S π J r s₀ R`
(module `Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation`), the
definition takes a chosen such `R` and extends it by zero off `S × S`
(`SameLeviFamily.extendByZero`, module
`Langlands.Endoscopy.GenericIntertwining.LeviChambers`). Otherwise it is the zero
family.

## Origin

This is Arthur's \(R_{P'|P}(\pi_{\lambda_0},\psi_{\lambda_0})\) at a point
\(\lambda_0\) where the meromorphic family \(r^{-1} J\) is holomorphic: the value
at \(\lambda_0\) of its holomorphic extension. The choice is harmless. Under the
hypotheses of `NormalizedValueUniqueStatement` (the compact picture: `G = Q.P K`
and every section lies in a flat family), all values agree on `S × S`, so
`normalizedValue` is the value there. Off `S × S` the family is zero, as the
restriction to \(\mathcal P(M)\) requires (see the Markdown page of
`Langlands.Endoscopy.GenericIntertwining.SameLeviGallery` for why the
relations cannot hold on all closed decompositions `M ⋉ N`).

## Scope

The definition is meaningful only where a normalized value exists. Existence at
purely imaginary parameters for the classical groups is part of Arthur's
Proposition 2.3.1, and nothing about it is asserted here.
