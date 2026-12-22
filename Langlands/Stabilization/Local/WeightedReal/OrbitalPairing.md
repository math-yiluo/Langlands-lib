# Orbital distributions and the pairing with Haar lines

Module `Langlands.Stabilization.Local.WeightedReal.OrbitalPairing`.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.1.3 (printed p. 474):

> notons `D_orb(M̃(ℝ), ω)` l'espace des distributions sur `C_c^∞(M̃(ℝ))`
> engendré par les intégrales orbitales relatives à des éléments
> `γ ∈ M̃(ℝ)`. Alors on peut définir `J^{G̃}_{M̃}(γ, f)` pour
> `γ ∈ D_orb(M̃(ℝ), ω) ⊗ Mes(M(ℝ))*` et `f ∈ C_c^∞(G̃(ℝ)) ⊗ Mes(G(ℝ))`.

The same page notes that over `ℝ` one has only the inclusion
`D_orb(M̃(ℝ), ω) ⊂ D_géom(M̃(ℝ), ω)`. The vanishing hypothesis on `J` below
is MW II.1.2 (printed pp. 185–186): the weighted orbital integral is zero
when `ω` is nontrivial on the centralizer, and by the Remarque there also
when `ω` is nontrivial on `Z_M(γ)`.

## Definitions

The setting is a group `G` (for MW, `M(ℝ)`) with a twisted space
`B : TwistedSpace G X` (for MW, `M̃(ℝ)`), and a choice `N p ≤ B.centralizer p`
of a closed subgroup of the centralizer of each point (for MW, the points
of the neutral centralizer `M_γ`). There is also a character
`ω : G →* ℂˣ` and a space of tests `V` read as functions on `X` by a linear
map `ev : V →ₗ[ℂ] (X → ℂ)`.

- `OrbitalDatum N`: a point `point`, a Haar measure `dg` on `G`, and an
  `OrbitMeasure dg (N point)`. That is a Haar measure `dh` on `N point` and
  a measure `ν` on `N point \ G` compatible with `dg` and `dh`.
- `orbitalRestriction B p h ω ev`: the linear map sending a test `f` to the
  function `N x ↦ ω(x) f(x⁻¹ p x)` on `N \ G`. By the convention of
  `SimultaneousTransfer.weightedOrbit` this is zero when `ω` is
  nontrivial on `N`.
- `orbitalForm B N hN ω ev hint t`: the orbital integral
  `f ↦ ∫_{N\G} ω(x) f(x⁻¹ p x) dν` of the datum `t`, as a linear form on
  `V`. The hypothesis `hint` is absolute convergence for every datum and
  test. Its value is `SimultaneousTransfer.orbital` at the datum.
- `orbitalDistributions B N hN ω ev hint`: `D_orb`, the span of all orbital
  forms in the space `V →ₗ[ℂ] ℂ` of all linear forms on tests. It is kept
  apart from `D_géom`. In the Library, `D_géom` for real groups is
  `realGeom` in `Langlands.Stabilization.Local.WeightedReal.RealGeometric`:
  continuous forms on the invariant quotient supported on finitely many
  classes.

## Statement

`OrbitalPairingStatement B N hN ω ev hint J` concerns a family
`J p dh ∈ Q`, for points `p` and Haar measures `dh` on `N p`, with values
in a complex vector space `Q`. For MW, `Q` is the space of linear forms on
`C_c^∞(G̃(ℝ)) ⊗ Mes(G(ℝ))`, and `J p dh` is the weighted orbital integral
`J^{G̃}_{M̃}(p, ω, ·)` computed with the centralizer measure `dh`.

Hypotheses on the orbital side:

1. `B.IsTopological`;
2. every `G`-conjugacy class in `X` is locally closed;
3. `N` is conjugation equivariant: for each `p` and `y` there is an
   isomorphism of topological groups `e : N p ≃ₜ* N (y⁻¹ p y)` with
   `e a = y⁻¹ a y`;
4. detection near the point: when `ω` is trivial on the full centralizer
   of the point of a datum, every neighbourhood of that point contains the
   support of some test on which the orbital form is nonzero;
5. vanishing: the orbital form of a datum is zero when `ω` is nontrivial on
   the full centralizer of its point.

For orbital integrals over a real group, 4 comes from positivity: a
nonnegative bump at the point, with `ω` trivial on the centralizer, has
nonzero orbital integral. 5 is the orbital-integral case of the vanishing in
MW II.1.2 and its Remarque (printed pp. 185–186): the integrand changes by a nontrivial
character of the centralizer. The statement keeps both as hypotheses.

Hypotheses on `J`:

6. Haar law: `J p dh' = c(dh', dh)⁻¹ • J p dh`, with `c(dh', dh)` the
   Haar scalar factor `haarScalarFactor dh' dh`, so `dh' = c(dh', dh) dh`;
7. conjugation law: if `e` is conjugation by `y` as in 3 and carries `dh` to
   `dh'`, then `J (y⁻¹ p y) dh' = ω(y)⁻¹ • J p dh`;
8. vanishing: `J p dh = 0` when `ω` is nontrivial on the full centralizer
   of `p`.

Conclusion: there is exactly one linear map
`Φ : orbitalSpan O ⊗[ℂ] Mes(G)* →ₗ[ℂ] Q` such that for every datum `t`,
`Φ (O_t ⊗ dg_t*) = J t.point t.orbit.dh`. Here `O = orbitalForm B N hN ω ev
hint`, `Mes(G)* = HaarLine.Dual G`, and `dg_t* = HaarLine.dualVec G t.dg`
is the dual vector of the Haar measure `dg_t` of the datum. This is the
assertion of MW V.1.3 that `J^{G̃}_{M̃}(γ, f)` is defined for
`γ ∈ D_orb(M̃(ℝ), ω) ⊗ Mes(M(ℝ))*`. The value on
`f ∈ C_c^∞(G̃(ℝ)) ⊗ Mes(G(ℝ))` is carried by `Q`.

The element `O_t ⊗ dg_t*` does not depend on the normalization of `dg_t`:
scaling `dg_t` by `c` scales the compatible quotient measure, hence `O_t`,
by `c`, and scales `dg_t*` by `c⁻¹`.

## Provenance

The definitions follow MW V.1.3 with the conventions of the Library's
orbital integrals: `SimultaneousTransfer.orbital`, its conjugation law
`SimultaneousTransfer.OrbitalCharacterStatement`, and its change of Haar
measures `HaarLine.orbital_haar_change`. The hypotheses 2–5 on the orbital
side give the inputs of the independence of orbital integrals on distinct
classes (`OrbitalIndependenceStatement`): a nonzero orbital form has `ω`
trivial on the centralizer by 5, so 4 applies to it. The hypotheses 6–8 are
the transformation laws of weighted orbital integrals in MW II.1.2 and
V.1.3.
