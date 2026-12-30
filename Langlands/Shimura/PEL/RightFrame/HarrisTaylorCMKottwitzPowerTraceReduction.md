# Kottwitz's right-frame power-trace identity from the case of nonzero fixed vectors

> **Historical CM chart.** The comparison in `CMHarrisKottwitzFixedVectorPowerTraceStatement` uses the original index. At `vθ` on the normalized tower use `θ.comp (starRingEnd ℂ)` for the right-frame polynomial. The conditional reductions retain their stated hypotheses. See [CM place and frame conventions](../../../../notes/harris/cm-frame-frobenius-conventions.md).

The declarations are in `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`. This
module states the proposition `RightFrame.CMHarrisKottwitzFixedVectorPowerTraceStatement`
and proves the theorem
`RightFrame.cmHarrisKottwitzPowerTraceIdentity_of_fixedVectorPowerTrace`. The theorem
derives `RightFrame.CMHarrisKottwitzPowerTraceIdentityStatement` (module
`RightFrame/HarrisTaylorCMKottwitzTraceIdentityInputs`) from that proposition. The
proposition restricts the power-trace identity to representations `π_f` with a nonzero
vector fixed by the level of `U`. The reduction takes that restricted identity as a
premise and supplies the sphericity clauses.

The parameter telescope (the data `D`, `C`, the geometric premises from `preservation` to
`htor`, the representability `q`, the coefficient field `K`, the representation `ρ`,
`existence`, `geometry`, `hRigid` and the small level `U`) and the derived-category
universes `wS` and `wR` are those of `RightFrame/HarrisTaylorCMKottwitzTraceIdentityInputs`,
verbatim. The local notations `derivedInstances(ℓ)`,
`vθ = (harrisPlace p₀ θ (Φ C.distinguished)).1` and `traceAt(v, a, P)` abbreviate the
derived-category instance family at universe `wS`, the place of `F` attached to `θ`, and
`CMHarrisKottwitzAtPlaceTrace … U ℓ lam πf v a P`. This predicate supplies
finite-dimensional `K_λ` trace models with automorphisms and the eventual power-trace
relation. In each degree, `CMHarrisLambdaTowerFixedVectorComparison` in that degree
implies an isomorphism from the model to the Hecke multiplicity space intertwining
its automorphism with geometric Frobenius.

## Relation to the parent-namespace module

The module `HarrisTaylorCMKottwitzPowerTraceReduction` (namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`) states
`CMHarrisKottwitzFixedVectorPowerTraceStatement` and proves the same reduction to
`CMHarrisKottwitzPowerTraceIdentityStatement`. Those two propositions use
`IsKottwitzPolynomial` of the ordinary component `π_{p₀}` in their chart clause. The two
propositions here differ from them only there: they use `IsKottwitzFramePolynomial`.
Everything else is verbatim.

The proof reuses two lemmas of that module, which do not involve Kottwitz's polynomial:

- `cmHarrisKottwitzAtPlaceTrace_zero_of_fixedVectors_eq_bot`: if `π_f` has no nonzero
  vector fixed by the level of `U`, `CMHarrisKottwitzAtPlaceTrace` holds at every place
  `v` with `a = 0` and every `P`. The Hecke multiplicity spaces vanish, because their
  source, the `U`-fixed vectors of `π_f ⊗ K_λ`, is zero. The zero spaces with their
  identity maps are models, and both sides of the trace identity vanish.
- `isSphericalIrreducible_of_fixedVectors_ne_bot`: if `π_f` is irreducible over `K̄` and
  has a nonzero vector fixed by the level of `U`, and at a prime `p₀` `F` is unramified,
  the level of `U` is `K_{p₀} × K^{p₀}` for the level `K_{p₀}` of an unramified chart `c`,
  and `π_f ≅ π_{p₀} ⊗ π^{p₀}`, then `c.IsSphericalIrreducible K̄ π_{p₀}`. No purity is
  used. This is the second statement of Kottwitz's §6 (printed p. 664) in the case
  `π_f^K ≠ 0`.

## Why the right-frame polynomial

The Hecke action on the Harris tower in the Library is the ordinary one: the map
`g ↦ op(g⁻¹)` of `HarrisTaylorCMSmallLevelGaloisTower` sends the ordinary level to the
right-frame level, on which Harris–Taylor's right translation of frames acts (III.1,
printed pp. 90–91, and III.2, printed pp. 94–96). Kottwitz's `P(π_p, E_v)` (1992, §1,
pp. 656–657) is formed for the Shimura datum with its frame action. Through
`g ↦ op(g⁻¹)` the frame double coset of the cocharacter `μ` becomes the ordinary double
coset of `−μ`. So, in terms of the ordinary component `π_{p₀}` that appears in
`π_f ≅ π_{p₀} ⊗ π^{p₀}`, it is the polynomial of `IsKottwitzFramePolynomial` (module
`Unitary/KottwitzFramePolynomial`): the representation `r_μ^∨` of highest weight `−w₀μ`
evaluated on the ordinary normalized Satake lift, with the same Frobenius normalization
(Kottwitz 1984, §2.1, Theorem 2.1.3, p. 294, and §2.2, (2.2.1), p. 295). Its roots are
the `p₀^{fd}/β` for the eigenvalues `β` of the operator `V(Φ_v)` formed with `μ` itself,
whose characteristic polynomial is the one detected by `IsKottwitzPolynomial`. At a
split rank-three prime with the Harris signature over an imaginary
quadratic field, the ordinary component `|ν|ₚ⁻¹` of the similitude multiplier `ν`
gets roots `p⁻¹, 1, p` from `IsKottwitzPolynomial` and roots `p, p², p³` from
`IsKottwitzFramePolynomial` (`Unitary/KottwitzFramePolynomial.md`). The frame power
sum is `p^{2k}` times the ordinary power sum. When the fixed-vector comparison
holds in every displayed degree, both identities would compute the same alternating
Frobenius trace on the Hecke multiplicity spaces at the given level and place.
The roots are rational, so each identity prescribes a rational value for that
trace, independently of the complex embedding. A nonzero signed coefficient `a`
for the frame power sums would require the varying coefficient `a · p^{2k}` for
the ordinary power sums. This replacement of the chart polynomial is the only
difference between
`RightFrame.CMHarrisKottwitzFixedVectorPowerTraceStatement` and the parent-namespace
`CMHarrisKottwitzFixedVectorPowerTraceStatement`, whose chart clause uses
`IsKottwitzPolynomial`.

## The proposition for nonzero fixed vectors

`RightFrame.CMHarrisKottwitzFixedVectorPowerTraceStatement` has the binders of
`RightFrame.CMHarrisKottwitzPowerTraceIdentityStatement`: division, reflex, irreducibility
of `ρ` over `K̄`, `π_f`, admissibility and irreducibility over `K̄`. It adds one hypothesis,
`fixedVectors πf (inverseOpposite U.obj).subgroup ≠ ⊥`: `π_f` has a nonzero vector fixed
by the level of `U`. It asks for one integer `a` and one finite set `S` of primes such
that:

- (auxiliary places) the auxiliary clause of
  `RightFrame.CMHarrisKottwitzPowerTraceIdentityStatement` holds verbatim: for every `ℓ`,
  both derived-category instance families, every `λ` above `ℓ` and every finite set `T` of
  finite places of `ℚ`, there are a place `p ∉ T` with `ℓ ≠ p`, a place `v` of `F` above
  `p` and a monic `P` of positive degree with `P(0) ≠ 0` satisfying
  `CMHarrisKottwitzAtPlaceTrace` at `v` with `a`;
- (chart places) at every prime `p₀ ∉ S` satisfying the chart hypotheses (`F` unramified
  at `p₀`, an unramified chart `c` whose level is the `p₀`-component of `U`, and
  `π_f ≅ π_{p₀} ⊗ π^{p₀}`), for every `θ`, square root `s` of `p₀` and `P` with
  `IsKottwitzFramePolynomial θ hΦ C.hodgeFunction (…) c πp s P`, and every coefficient
  place above `ℓ ≠ p₀`, the identity `CMHarrisKottwitzAtPlaceTrace` holds at `vθ` with
  `a` and `P`. This is the second chart clause of
  `RightFrame.CMHarrisKottwitzPowerTraceIdentityStatement`, verbatim.

The proposition asks only for an integer `a` that works for every place, coefficient
place and derived-category instance at once. Kottwitz's route gives
`a = |ker¹(ℚ, G)| · a(π_f)`, with the signed coefficient `a(π_f)` of (5.5) defined on
printed p. 657. His (5.1) counts points on one copy of the canonical model (*Points*,
(19.6), p. 442). The schemes of the tower represent the moduli problem, and the moduli
scheme is the disjoint union of `|ker¹(ℚ, G)|` copies of the canonical model, isomorphic
compatibly with the Hecke action and the `λ`-adic sheaves (*Points*, §8, p. 400;
Harris–Taylor, III.1, p. 92, for `X_U(ℂ)`). So the Hecke multiplicity spaces of the
tower are `|ker¹(ℚ, G)|` copies of those of one canonical model. The proposition is
Kottwitz's (5.5) (p. 663) for `π_f` with `π_f^K ≠ 0`, at the places of the unramified
charts, without the weight statement. The clauses "`a ≠ 0` implies `π_{p₀}` spherical"
and "if `π_{p₀}` is not spherical the identity holds with `P = 1`" of the target are left
out, because the reduction proves them.

## The reduction

`RightFrame.cmHarrisKottwitzPowerTraceIdentity_of_fixedVectorPowerTrace` proves
`RightFrame.CMHarrisKottwitzPowerTraceIdentityStatement.{wS, wR}` from
`RightFrame.CMHarrisKottwitzFixedVectorPowerTraceStatement.{wS, wR}`, by cases on whether
`π_f` has a nonzero `U`-fixed vector. The proof is that of the parent-namespace reduction,
unchanged.

- No such vector: take `a = 0` and `S = ∅`. For the auxiliary clause, the finite places of
  `ℚ` are infinite (`Rat.HeightOneSpectrum.primesEquiv`), so some `p` lies outside
  `T ∪ {ℓ}`; `v` is any place of `F` above `p` and `P = X − 1`. Every identity, including
  those of both chart clauses, comes from
  `cmHarrisKottwitzAtPlaceTrace_zero_of_fixedVectors_eq_bot`, which holds for every `P`.
  The sphericity clause is vacuous because `a = 0`.
- Such a vector exists: `a`, `S`, the auxiliary clause and the right-frame polynomial
  clause come from the hypothesis. At each prime of the chart clauses,
  `isSphericalIrreducible_of_fixedVectors_ne_bot` makes `π_{p₀}` spherical. This proves
  the sphericity clause, and the non-spherical clause holds vacuously.

The choice `a = 0` in the first case is consistent with Kottwitz. His `W^i(π_f)` is
`Hom(π_f^K, H^i)`, which vanishes when `π_f^K = 0`. Two of his constructions assume
`π_f^K ≠ 0`: the Hecke test function `f` acting on `π_f^K` by a scalar with
`tr π_f^K(f) = 1` (p. 655), and Lemma 4.2 on `a(π_f)` (p. 660).

## What the proposition requires

Kottwitz's proof of (5.5) for `π_f` with `π_f^K ≠ 0` uses:

- an isolating Hecke function `f` (§1, p. 655, conditions (a)–(c) on pp. 655–656). The
  module `HarrisTaylorCMKottwitzIsolatingHeckeFunction` states its existence on this tower
  and proves that the power-trace identity for the Hecke-projected traces implies
  `CMHarrisKottwitzAtPlaceTrace`;
- the Lefschetz–Kottwitz point count (5.1) (printed pp. 661–662). It uses the smooth
  projective model at `v` and the formula for `tr(f × Φ_v^j; H)` of *Points on some
  Shimura varieties over finite fields* (§§16–19), which reduces to (5.1) because
  `ℜ(I₀/ℚ)` vanishes (§2, Lemma 2, p. 658). In *Points*, (19.5) (p. 442) is the count on
  the whole moduli scheme, which is the disjoint union of `|ker¹(ℚ, G)|` copies of the
  canonical model (§8); (19.6) is the count on a single copy;
- the base-change function `f_j` with `tr π_p(f_j) = tr(Φ_v^j; V(π_p, E_v))` for
  unramified `π_p` (p. 662), Lemma 3.1 (p. 659) and the base-change fundamental lemma,
  giving (5.2) (p. 663);
- Lemma 4.1 and the trace formula (4.1) (p. 660), giving (5.3) (p. 663);
- pseudo-coefficients at infinity, the definition of `a(π_f)` and Lemma 4.2 (p. 660),
  giving (5.4)–(5.5) (p. 663);
- the normalization identifying Kottwitz's `P(π_p, E_v)` for the frame datum with
  `IsKottwitzFramePolynomial` of the ordinary component.

For the auxiliary clause, (5.5) holds at every place above all but finitely many primes,
so the auxiliary place can be taken outside any finite set `T`.

## Sources

R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), 653–665, registered
`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`: §1, printed
pp. 655–657 (`W^i(π_f) = Hom(π_f^K, H^i)`, the normalization `tr π_f^K(f) = 1`, the
conditions (a)–(c) on the good primes, `P(π_p, E_v)`, the definition of `a(π_f)`); §2,
p. 658 (Lemma 2); §3, p. 659 (Lemma 3.1); §4, p. 660 ((4.1), Lemmas 4.1 and 4.2, with
`π_f^K ≠ 0`); §5, pp. 661–663 ((5.1)–(5.5)); §6, p. 664 (the second paragraph).

R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math.
Soc. 5 (1992), 373–444, registered `kottwitz-1992-points-shimura-finite-fields`,
SHA-256 `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`: §8, p. 400
(the moduli scheme as `|ker¹(ℚ, G)|` copies of the canonical model) and §§16–19, with
(19.5)–(19.6) on p. 442.

R. E. Kottwitz, *Shimura varieties and twisted orbital integrals*, Math. Ann. 269 (1984),
registered `kottwitz-1984-shimura-varieties-twisted-orbital-integrals`, SHA-256
`06865acdd7ae68219ae05b5bd6bab99ab4c44f770326a22e88338d1b0be5bd7a`: Theorem 2.1.3,
printed p. 294, and formula (2.2.1), printed p. 295 (the representation `r_μ` and the
normalized spherical trace).

M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
Princeton University Press (2001), registered
`harris-taylor-2001-geometry-cohomology-simple-shimura`, SHA-256
`5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`: III.1, printed
pp. 90–91, and III.2, printed pp. 94–96 (right translation of frames and the Hecke
action); III.1, printed p. 92 (`X_U(ℂ)` as `# ker¹(ℚ, G_τ)` copies).

The proposition transcribes these sources onto the Library's objects. The reduction is an
internal derivation and adds no mathematical claim beyond them.
