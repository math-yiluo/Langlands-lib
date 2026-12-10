# Assembly of the association of Euler–Poincaré and twisted Lefschetz functions

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincare.Assembly` derives the three
conclusions (1)–(3) of `Langlands.RealReductive.UnitaryEulerPoincareAssociationStatement` from a
list of explicit inputs. The other modules of `UnitaryEulerPoincare` prove these inputs.

## Results

- `twistedOrbitalIntegral_const_mul` and `Langlands.TraceFormula.orbitalIntegral_const_mul`: (twisted) orbital integrals
  are homogeneous, `O(a f) = a O(f)`.
- `assembly p hp σ μG μU hconj hellU hellN hmassU hmassG hcountU hcountG hintU hintG trG trU ε hε hsign
  φEP fEP hφc hφs hfc hfs hL2 hL3 hE2 hE3`. The inputs are:
  - `hconj`: regularity and ellipticity are invariant under conjugation in `GL_n(ℂ)`;
  - `hellU`, `hellN`: a regular elliptic point is conjugate to a point of `U` and to a twisted norm;
  - `hmassU`, `hmassG`: the centralizer measures of `OrbitMeasures` of density `c` at regular
    elliptic `γ ∈ U`, and at `δ` with regular elliptic norm, have total mass `c (2π)^n`, `c > 0`;
  - `hcountU`, `hcountG`: a `UnitaryStableClass` at a regular elliptic point has `binom(n, p)`
    members, and a `TwistedStableClass` at a point with regular elliptic norm has `2^n` members;
  - `hintU`, `hintG`: the orbit functions of continuous compactly supported functions are integrable
    at regular points;
  - functions `trG`, `trU` and `ε = ±1` with `trG δ = ε trU γ` whenever `N δ` is conjugate to `γ`;
  - the orbital integral hypotheses of the statement on `φ^EP` and `f^EP`, with `trG`, `trU` in place
    of the traces.

  The conclusion is the conjunction (1)–(3) of the statement for
  `φ = ε (-1)^{pq} 2^{-n} φ^EP` and `f = (-1)^{pq} binom(n, p)⁻¹ f^EP`.

## Proof of `assembly`

Write `s = (-1)^{pq}`, `N = binom(n, p)` and `m = c (2π)^n`. By homogeneity and the masses:

- at regular elliptic `γ' ∈ U`, `O_{γ'}(f) = s N⁻¹ trU(γ') / m`;
- at `δ'` with regular elliptic norm, `O_{δ'θ}(φ) = ε s 2^{-n} trG(δ') / m`;
- at regular non-elliptic points both vanish.

`trG` is constant on stable twisted classes with elliptic norm, because both values equal
`ε trU(t)` for a unitary point `t` conjugate to the norm (`hellU`, `hsign`). Likewise `trU` is
constant on stable classes in `U` at regular elliptic points: for a twisted norm `N δ` conjugate to
them (`hellN`), all values equal `ε⁻¹ trG(δ)` by `hsign`. For the matching clause of
`IsAssociated`: at regular elliptic `γ`, the `N` members of a `UnitaryStableClass` and the `2^n`
members of a `TwistedStableClass` at `δ` with `N δ` conjugate to `γ` each contribute the same value,
so both stable sums equal `s trU(γ) / m` (using `ε² = 1`). At regular non-elliptic `γ` both sums
vanish. The first two clauses of `IsAssociated` are `hintU`, `hintG`; the clause on norms not
conjugate into `U` holds because such a regular norm is not elliptic (`hellU`), so the integral
vanishes. Conclusion (2) is the vanishing at non-elliptic norms together with the constancy of
`trG` on stable twisted classes. Conclusion (3) holds because the `2^n` members of the stable
twisted class all have the value of `δ`.

## Sources

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de
GL(n)*, Publ. Math. IHÉS 73 (1991): §3.4, (3.19), printed p. 118 (association), and (4.15), printed
p. 125 (matching of stable orbital integrals). Clozel–Labesse, *Changement de base pour les
représentations cohomologiques de certains groupes unitaires*, Appendice A of Labesse, Astérisque
257 (1999): Théorème A.1.1, printed p. 121 (stable orbital integrals for trivial coefficients), and
Corollaire A.1.2, printed p. 123, which states the association up to an unspecified positive
constant; the remark following it gives the class count `d(I_p(ℝ)) = binom(n, p)`. The twisted
class count `d(G) = 2^n` for `G = GL_n(ℂ)` is Theorem 5.1 of Clozel–Labesse, *Orbital integrals and
distributions*, Clay Math. Proc. 13 (2011), printed p. 114. The normalization of the scalar, the
explicit factors `s / binom(n, p)` and `ε s 2^{-n}` relative to the common trace density `c`, is
not taken from these sources: it is the calculation implemented in this module, the items *Values*
to *(3)* of the derivation in the Markdown page of `UnitaryEulerPoincareAssociationStatement`.
