# Semi-finite twisted representations

The source is Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. II, X.5.3, pp. 1207–1208.

## Components and coefficients

Fix an `AdelicSpectrum` indexed by \(I\). It consists of actual
`AdelicOmegaRep` on the same twisted space, irreducible in the dense
simple test-module realization of `AdelicCharacter`. Use one representative
with one twisting operator per ordinary test-module class in this family.
Thus a scalar normalization of the twisted character is fixed before taking
coefficients. The family need not exhaust the dual.

Each component \(\pi_i\) comes with its infinitesimal character \(\nu_i\)
satisfying the weak central equation of `AdelicSpectralLabel`. For every
\(V\supseteq V_{\rm ram}\), a component unramified outside \(V\) must
have a spherical character there, in the normalization giving the level
volume one. Finite sets in Lean list only the finite places, with all
archimedean places understood. The levels outside \(V_{\rm ram}\) are
taken to be the spherical levels in the application.

The formal combination \(\pi=\sum_{i\in I}a_i\pi_i\) has coefficients
`a : I → ℂ`. Only \(a_i\ne 0\) count as components. No global finiteness
of this support is required. `infinitesimalPart` and `part` implement the
two restrictions in the paragraph following X.5.3(v) by the formulas
\[
  (\pi_\nu)_i=1_{\nu_i=\nu}a_i,\qquad
  (\pi_\nu(c^V))_i=
    1_{\pi_i\text{ has outside label }c^V}(\pi_\nu)_i.
\]
The outside label includes existence of a nonzero fixed vector.
`UnramifiedOff` on a combination expresses the common unramified
hypothesis of that paragraph.

## The conditions

`AdelicSpectrum.SemiFinite` consists of coefficients satisfying
`IsSemiFinite`. Write \(\Theta_i(f)\) for the twisted trace with the
full adelic left Haar measure, in the coordinate \(x\delta\). Type
restrictions refer to both sides of the test as in `AdelicCompactTypes`.
The norms use a fixed `AdelicSpectralNorms`.

1. Every \(\nu_i\) on the support is Hermitian.
2. For any fixed finite collections of infinite compact types there is
   \(R>0\) with \(\|\operatorname{Re}\nu_i\|\le R\) for all components
   whose trace is nonzero on some test of those types.
3. Fix \(V\supseteq V_{\rm ram}\), \(R'>0\), a finite collection of
   infinite types, and a compact open subgroup \(J\) at the finite
   places in \(V\). Only finitely many pairs \((\nu,c^V)\) with
   \(\|\operatorname{Im}\nu\|\le R'\) occur among components having one
   of those infinite types and nonzero trace on some \(J\)-bi-invariant
   test. Finiteness of pairs is equivalent to finiteness of both projections.
4. Fix \(V\supseteq V_{\rm ram}\), \(\nu\), \(c^V\), and finite
   collections of \(K_V\)-types. Only finitely many components of
   \(\pi_\nu(c^V)\) have nonzero trace on some test of these types.
   The quantifier on \(c^V\) is understood as in X.5.4, p. 1210, in
   the lemma comparing the three bases.
5. For fixed global types \(\mathcal K\) and \(\nu\), `visible` selects
   the components of \(\pi_\nu\) with nonzero trace on some test of those
   types. `typePart` restricts \(a\) to this set, giving
   \(\pi_\nu^{\mathcal K}\). The finite length stated in (v) is recorded
   explicitly by `finite_at_types`. For every test \(f\) of these types,
   require
   \[
      \sum_\nu \left|\sum_i (\pi_\nu)_i \Theta_i(f)\right|<\infty .
   \]
   Indeed a nonzero inner summand witnesses visibility by \(f\) itself.
   The inner sum `traceAt` therefore uses only the finite set selected
   for \(\pi_\nu^{\mathcal K}\). The outer sum of `traceAt` defines
   `trace`. Absolute convergence concerns the grouped traces and allows
   cancellation within each infinitesimal character.

The sum operations are defined on arbitrary coefficients by Lean's
`tsum` convention. Their use as convergent series requires the indicated
finiteness and summability conditions. The definition does not prove the
assertion in (v) that finite length follows from the preceding conditions.
