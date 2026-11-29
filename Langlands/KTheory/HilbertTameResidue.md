# Residue coordinates for the tame Hilbert symbol

Let \(F\) be a nonarchimedean local field with valuation ring
\(\mathcal{O}_F\) (`𝒪[F]`) and residue field \(k\) (`𝓀[F]`), and let
\(q = |k|\) (`Nat.card 𝓀[F]`).

`discreteResidueEquiv` identifies the residue field of the valuation
ring of the normalized integer-valued valuation
`Langlands.ClassFieldTheory.Local.discreteLocalValuation` (the residue
field in which `Langlands.KTheory.tameSymbol` of that valuation takes
its values) with
the intrinsic residue field \(k\). The two valuations are equivalent,
so they define the same valuation ring, and the identification is the
map of residue fields induced by that equality of subrings.
`discreteResidueEquiv_residue` states that it sends the residue of an
element to the residue of the same element of \(\mathcal{O}_F\).

For positive \(n\), `rootsOfUnityReduction` is the homomorphism
\(\mu_n(F) \to k^\times\) given by ordinary reduction
`Langlands.GaloisCohomology.Local.unitsToResidue` on the units of
\(\mathcal{O}_F\). A root of unity \(\zeta\) lies in
\(\mathcal{O}_F^\times\) because \(v(\zeta)^n = 1\) forces
\(v(\zeta) = 1\) by strict monotonicity of the \(n\)-th power on the
value group (`rootOfUnityIntegerUnit`).

Assume now that \(n\) is invertible in \(k\) (`(n : 𝓀[F]) ≠ 0`) and that
\(F\) contains a primitive \(n\)-th root of unity
(`(primitiveRoots n F).Nonempty`).

- `rootsOfUnityReduction_injective`: reduction is injective on
  \(\mu_n(F)\). Two roots of \(X^n - 1\) in \(\mathcal{O}_F\) with the
  same residue are equal, by the simple-root criterion
  `Langlands.GaloisCohomology.Local.eq_of_pow_eq_one_of_residue_eq`;
  this injectivity needs only that \(n\) is invertible in \(k\).
- `rootDegree_dvd_residueCard_sub_one`: \(n \mid q - 1\). The group
  \(\mu_n(F)\) has \(n\) elements, and reduction embeds it in
  \(k^\times\), of order \(q - 1\).
- `rootsOfUnityResidueEquiv`: reduction is an isomorphism
  \(\mu_n(F) \cong \mu_n(k)\). It is injective, \(\mu_n(F)\) has \(n\)
  elements, and \(X^n - 1\) has at most \(n\) roots in \(k\).
- `tameResiduePower`: the homomorphism \(k^\times \to \mu_n(F)\) sending
  \(z\) to the root of unity whose reduction is \(z^{(q-1)/n}\).
  It is the power map \(z \mapsto z^{(q-1)/n}\) into \(\mu_n(k)\),
  followed by the inverse of `rootsOfUnityResidueEquiv`.
  `rootsOfUnityReduction_tameResiduePower` states the defining
  property, and `eq_tameResiduePower` states that this property
  determines the homomorphism.

The power is the positive power \((q-1)/n\). This module does not
compare these maps with the Hilbert symbol and does not fix a sign
convention for the tame symbol.

These are the residue coordinates of the tame case of Gan–Gao,
*The Langlands–Weissman Program for Brylinski–Deligne Extensions*,
Astérisque 398 (2018), §4.1, printed p. 207
(`gan-gao-2018-langlands-weissman-program`). There the prime-to-\(p\)
part of \(\mu(F)\) is identified with \(\kappa^\times\), and a degree
\(n\) extension with \((n, p) = 1\) is pushed out from the tame
extension by \(\kappa^\times\).
