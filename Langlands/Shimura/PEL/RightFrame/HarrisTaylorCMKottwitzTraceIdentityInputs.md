# Kottwitz's trace identity without purity with the right-frame polynomial, from three inputs

> **Historical CM chart.** The comparison in `CMHarrisKottwitzPowerTraceIdentityStatement` uses the original index. At `vθ` on the normalized tower use `θ.comp (starRingEnd ℂ)` for the right-frame polynomial. The conditional reductions retain their stated hypotheses. See [CM place and frame conventions](../../../../notes/harris/cm-frame-frobenius-conventions.md).

The declarations are in `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`. This
module states one proposition about the Harris CM tower at a fixed small level `U`,

- `RightFrame.CMHarrisKottwitzPowerTraceIdentityStatement`,

and proves the theorem `RightFrame.cmHarrisKottwitzTraceIdentity_of_inputs`. The theorem
derives `RightFrame.CMHarrisKottwitzTraceIdentityStatement` of the module
`RightFrame/HarrisTaylorCMKottwitzRegularStatement` from this proposition and the two
propositions `CMHarrisKottwitzGoodReductionUnramifiedStatement` and
`CMHarrisKottwitzCohomologyDegreeBoundStatement` of the module
`HarrisTaylorCMKottwitzTraceIdentityInputs` (namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`). This is Kottwitz's (5.1)–(5.6) without the
weight condition, with Kottwitz's polynomial `P(π_p, E_v)` written in the right-frame
convention. The module does not prove the three propositions, so it does not prove
`RightFrame.CMHarrisKottwitzTraceIdentityStatement` outright.

The parameter telescope (the data `D`, `C`, the geometric premises from `preservation` to
`htor`, the representability `q`, the coefficient field `K`, the representation `ρ`,
`existence`, `geometry`, `hRigid` and the small level `U`) and both derived-category
universes `wS` and `wR` are those of `RightFrame/HarrisTaylorCMKottwitzRegularStatement`,
verbatim. The local notations `derivedInstances(ℓ)`, `vθ = (harrisPlace p₀ θ (Φ C.distinguished)).1`
and `traceAt(v, a, P)` abbreviate the derived-category instance family at universe `wS`,
the place of `F` attached to `θ`, and `CMHarrisKottwitzAtPlaceTrace … U ℓ lam πf v a P`.

## What is reused

The module `HarrisTaylorCMKottwitzTraceIdentityInputs` splits Kottwitz's §5 into three
inputs and proves the same reduction for the target `CMHarrisKottwitzTraceIdentityStatement`
in the parent namespace, whose chart clauses use `IsKottwitzPolynomial`. Two of its inputs
do not involve Kottwitz's polynomial and are used here unchanged:

- `CMHarrisKottwitzGoodReductionUnramifiedStatement`: a finite set `S₀` of finite places of
  `ℚ`, independent of the coefficient place, the degree and the derived-category instances,
  outside which the inertia at every place `v` of `F` above `p ≠ ℓ` acts trivially on the
  level-`U` `λ`-adic cohomology `H^i(S_U ×_F F̄, W)_λ` in every degree `i`;
- `CMHarrisKottwitzCohomologyDegreeBoundStatement`: the level-`U` `λ`-adic cohomology is a
  subsingleton in every degree `i > 2(n − 1)`.

The proof also uses, from the same module, the definition `CMHarrisKottwitzAtPlaceTrace` and
two proved lemmas:

- `CMHarrisKottwitzAtPlaceTrace … ℓ lam πf v a P` asserts a field embedding
  `j : K_λ →+* ℂ`, finite-dimensional `K_λ`-spaces `M i` with linear automorphisms `T i`
  for `i ≤ 2(n − 1)`, the eventual identity
  `Σ_i (−1)^i j(tr(T_i^k)) = a · Σ_{roots z of P at j|_K} z^k` for all large `k`, and, in each
  degree `i` under the fixed-vector comparison `CMHarrisLambdaTowerFixedVectorComparison`,
  an isomorphism from `M i` to the Hecke multiplicity space in degree `i` carrying `T i` to
  geometric Frobenius at `v`. This is Kottwitz's (5.5) at `v` for the polynomial `P`.
- `cmHarrisKottwitz_traceIdentity_atPlace`: for monic `P` with `P(0) ≠ 0`, unramifiedness
  of the level cohomology at `v` in every degree `i ≤ 2(n − 1)` and
  `CMHarrisKottwitzAtPlaceTrace` at `v` give `CMHarrisKottwitzFrobeniusComparison` at `v`
  with `H i = charpoly (T i)` and `CMHarrisKottwitzTraceIdentity (n − 1) a` at `j ∘ (K → K_λ)`
  (the passage from (5.5) to (5.6)).
- `subsingleton_cmHarrisHeckeMultiplicity_of_level`: under the fixed-vector comparison in
  degree `i`, vanishing of the level cohomology in degree `i` makes the Hecke multiplicity
  space in degree `i` a subsingleton.

The definitions `CMHarrisKottwitzTraceIdentity` and `CMHarrisKottwitzFrobeniusComparison`
are shared by the parent-namespace and right-frame targets, so these lemmas apply to the
right-frame target verbatim.

## The right-frame trace input

`RightFrame.CMHarrisKottwitzPowerTraceIdentityStatement` has the binders of the target:
division, reflex, irreducibility of `ρ` over `K̄`, `π_f`, admissibility and irreducibility
over `K̄`. It asks for one integer `a` and one finite set `S` of primes such that:

- (auxiliary places) for every `ℓ`, both derived-category instance families, every `λ`
  above `ℓ` and every finite set `T` of finite places of `ℚ`, there are a place `p ∉ T`
  with `ℓ ≠ p`, a place `v` of `F` above `p` and a monic `P` of positive degree with
  `P(0) ≠ 0` satisfying `CMHarrisKottwitzAtPlaceTrace` at `v` with `a`;
- (chart places) at every prime `p₀ ∉ S` satisfying the target's hypotheses (`F`
  unramified at `p₀`, an unramified chart `c` whose level is the `p₀`-component of `U`,
  and a decomposition `π_f ≅ π_{p₀} ⊗ π^{p₀}`), three clauses hold:
  - if `a ≠ 0` then `π_{p₀}` is spherical (`c.IsSphericalIrreducible`);
  - for every `θ`, square root `s` of `p₀` and `P` with
    `IsKottwitzFramePolynomial θ hΦ C.hodgeFunction (…) c πp s P`, and every coefficient
    place above `ℓ ≠ p₀`, `CMHarrisKottwitzAtPlaceTrace` holds at `vθ` with `a` and `P`;
  - if `π_{p₀}` is not spherical, then for every `θ` and every coefficient place above
    `ℓ ≠ p₀`, it holds at `vθ` with `a` and `P = 1`: the alternating power traces vanish
    for all large exponents.

The auxiliary clause is the auxiliary clause of the parent-namespace
`CMHarrisKottwitzPowerTraceIdentityStatement`, and the first and third chart clauses are
its chart clauses verbatim. The second chart clause differs only in the polynomial: the
parent proposition uses `IsKottwitzPolynomial`, this one `IsKottwitzFramePolynomial`, which
is the polynomial of the target `RightFrame.CMHarrisKottwitzTraceIdentityStatement`.

The second and third chart clauses are Kottwitz's (5.5) and the sentence before it: the
trace is `0` unless `π_p` is unramified (printed p. 663). The first is the second statement of
§6 (printed p. 664); Kottwitz derives it using purity, and the proposition keeps it as a
separate clause. The derivation without purity sketched in
`HarrisTaylorCMKottwitzTraceIdentityInputs.md` (a nonzero model `M i` at an auxiliary place
from `a ≠ 0`, then a nonzero chart-level fixed vector under the fixed-vector comparison)
uses only the auxiliary clause, so it applies here unchanged. The auxiliary clause
quantifies over every finite set `T` so that the auxiliary place can avoid the bad set
`S₀` of the good-reduction input; Kottwitz's argument gives (5.5) at every place above all
but finitely many primes.

## Why the right-frame polynomial

The Hecke action on the Harris tower in the Library is the ordinary one: the map
`g ↦ op(g⁻¹)` of `HarrisTaylorCMSmallLevelGaloisTower` sends the ordinary level to the
right-frame level, on which Harris–Taylor's right translation of frames acts (III.1,
printed pp. 90–91, and III.2, printed pp. 94–96). Kottwitz's `P(π_p, E_v)` is formed for
the Shimura datum with its frame action. Through `g ↦ op(g⁻¹)` the frame double coset of
the cocharacter `μ` becomes the ordinary double coset of `−μ`. `IsKottwitzFramePolynomial`
(module `Unitary/KottwitzFramePolynomial`) evaluates the representation `r_μ^∨` of
highest weight `−w₀μ` on the ordinary normalized Satake lift of `π_{p₀}`, with the same
geometric Frobenius factor `(√p₀)^{f(n−1)}`, where `f` is the residue degree of the reflex
completion. Its roots are the `p₀^{f(n−1)}/β`, with multiplicity, for the eigenvalues `β` of
the operator `V(Φ_v)` formed with `μ` itself on the ordinary Satake lift. So the second chart clause is Kottwitz's
(5.5) for the frame datum, written in terms of the ordinary Hecke component `π_{p₀}` that
appears in the decomposition `π_f ≅ π_{p₀} ⊗ π^{p₀}` of the target. The Lean proof does not
use this description: it only uses the two properties below.

## The reduction

`RightFrame.cmHarrisKottwitzTraceIdentity_of_inputs` proves
`RightFrame.CMHarrisKottwitzTraceIdentityStatement.{wS, wR}` from
`CMHarrisKottwitzGoodReductionUnramifiedStatement.{wS, wR}`,
`CMHarrisKottwitzCohomologyDegreeBoundStatement.{wS, wR}` and
`RightFrame.CMHarrisKottwitzPowerTraceIdentityStatement.{wS, wR}`. It takes `a` from the
trace input and enlarges `S` by the primes under `S₀`, obtained through
`Rat.HeightOneSpectrum.primesEquiv`. The private lemma `primesEquiv_rationalPrimePlace`
shows that the prime of `rationalPrimePlace p₀` is `p₀`, so a prime outside the enlarged
set has its place outside `S₀`. It repeats the private lemma of the same name in
`HarrisTaylorCMKottwitzTraceIdentityInputs`, which is not accessible here.

- Auxiliary clause: the trace input is applied with `T = S₀`. The resulting place
  `p ∉ S₀` gives unramifiedness in every degree, and
  `cmHarrisKottwitz_traceIdentity_atPlace` gives the Frobenius comparison and the identity.
- Vanishing above `2(n − 1)`: from the degree bound by
  `subsingleton_cmHarrisHeckeMultiplicity_of_level`.
- Chart clauses: sphericity is taken over. For a right-frame Kottwitz polynomial, `P` is
  monic by `IsKottwitzFramePolynomial.monic_and_natDegree` and `P(0) ≠ 0` by
  `IsKottwitzFramePolynomial.eval_zero_ne_zero` (the image of `P` in `K̄[X]` is the
  characteristic polynomial of an invertible matrix). Unramifiedness at `vθ` comes from
  `S₀`, since `vθ` lies above `rationalPrimePlace p₀ ∉ S₀`, and
  `cmHarrisKottwitz_traceIdentity_atPlace` concludes. The non-spherical clause is the same
  with `P = 1`, which is monic with `1(0) = 1 ≠ 0`.

## What the inputs require

The two inputs of `HarrisTaylorCMKottwitzTraceIdentityInputs` require, as described there,
smooth projective integral models of the Harris tower at the good places with compatible
extensions of the coefficient sheaves (for smooth and proper base change, Milne VI,
Corollary 4.2), and the cohomological dimension bound for the torsion stages (Milne VI,
Theorem 1.1). The right-frame trace input requires the Lefschetz–Kottwitz point count (5.1),
the stable trace formula and the base-change fundamental lemma ((5.2)–(5.3)),
pseudo-coefficients at infinity and Lemma 4.2 (printed p. 660) for (5.4)–(5.5), and the
normalization identifying Kottwitz's `P(π_p, E_v)` for the frame datum with
`IsKottwitzFramePolynomial` of the ordinary component.

## Sources

R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), 653–665, registered
`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`: §1, printed
pp. 655–657 (the polynomial `P(π_p, E_v)`); §5, printed pp. 661–663 ((5.1)–(5.6)); §6,
printed p. 664 (the second paragraph).

R. E. Kottwitz, *Shimura varieties and twisted orbital integrals*, Math. Ann. 269 (1984),
registered `kottwitz-1984-shimura-varieties-twisted-orbital-integrals`, SHA-256
`06865acdd7ae68219ae05b5bd6bab99ab4c44f770326a22e88338d1b0be5bd7a`: §2.1, Lemma 2.1.2 and
Theorem 2.1.3, printed p. 294, and §2.2, formula (2.2.1), printed p. 295, for the
representation `r_μ` and the normalized spherical trace used with the transported
cocharacter.

M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
Princeton University Press (2001), registered
`harris-taylor-2001-geometry-cohomology-simple-shimura`, SHA-256
`5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`: III.1, printed
pp. 90–91, and III.2, printed pp. 94–96, for right translation of frames and the Hecke
action with coefficients.

The proposition transcribes these sources onto the Library's objects. The reduction is an
internal derivation and adds no mathematical claim beyond them.
