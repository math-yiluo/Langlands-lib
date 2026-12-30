# Kottwitz's (5.1)–(5.5) for the Hecke-projected cohomology, with the right-frame polynomial

> **Historical CM chart.** The comparison in `CMHarrisKottwitzHeckeTraceStatement` uses the original index. At `vθ` on the normalized tower use `θ.comp (starRingEnd ℂ)` for the right-frame polynomial. The conditional reductions retain their stated hypotheses. See [CM place and frame conventions](../../../../notes/harris/cm-frame-frobenius-conventions.md).

The declarations are in `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`. This
module states the proposition `RightFrame.CMHarrisKottwitzHeckeTraceStatement` and proves
the theorem `RightFrame.cmHarrisKottwitzFixedVectorPowerTrace_of_heckeTrace`. The theorem
derives `RightFrame.CMHarrisKottwitzFixedVectorPowerTraceStatement` (module
`RightFrame/HarrisTaylorCMKottwitzPowerTraceReduction`) from that proposition and from
`CMHarrisKottwitzIsolatingHeckeFunctionStatement` (module
`HarrisTaylorCMKottwitzIsolatingHeckeFunction`, namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`). The reduction takes both propositions
as premises.

The parameter telescope (the data `D`, `C`, the geometric premises from `preservation` to
`htor`, the representability `q`, the coefficient field `K`, the representation `ρ`,
`existence`, `geometry`, `hRigid` and the small level `U`) and the derived-category
universes `wS` and `wR` are those of `RightFrame/HarrisTaylorCMKottwitzPowerTraceReduction`,
verbatim. The local notations `derivedInstances(ℓ)`,
`vθ = (harrisPlace p₀ θ (Φ C.distinguished)).1` and `heckeTraceAt(s, c, v, a, P)`
abbreviate the derived-category instance family at universe `wS`, the place of `F`
attached to `θ`, and `CMHarrisKottwitzHeckeTraceAt … U ℓ lam s c v a P`.

## Kottwitz's two steps

Kottwitz (*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992)) proves (5.5) for an irreducible admissible `π_f` with
`π_f^K ≠ 0` in two steps.

1. In §1 (printed p. 655, conditions (a)–(c) on pp. 655–656) he chooses a Hecke function
   `f^∞` of level `K` that acts by `0` on the irreducible constituents of the cohomology
   other than those isomorphic to `π_f^K`, with `tr π_f(f^∞) = 1`, and that is `f^p` times
   the unit of the Hecke algebra of `K_p` outside a finite set `S_bad`. On p. 661 he notes
   that `f^∞` was chosen so that `tr(Φ_v^j; W(π_f)_λ) = tr(f^∞ × Φ_v^j; H_λ)`.
2. In §5 (pp. 661–663) he computes `tr(f^∞ × Φ_v^j; H_λ)` by (5.1)–(5.5).

On the Harris CM tower, the first step is `CMHarrisKottwitzIsolatingHeckeFunctionStatement`.
It provides a Hecke function `h = ∑_{g ∈ s} c(g) [K_U g K_U]` over `K` with a finite set
`S₁` of primes (`IsCMHarrisKottwitzIsolatingHeckeDatum`: trace `1` on `π_f^{K_U}`, the unit
at every `p ∉ S₁`, zero on the other constituents over every field above `K_λ`), with the
degreewise projection `tr(h_λ ∘ γ | N^i_λ) = tr(γ | W^i(π_f)_λ)`. Here `N^i_λ` is the
space of vectors of the tower cohomology fixed by the ordinary level `K_U` of `U`, and
`W^i(π_f)_λ` is the Hecke multiplicity space `cmHarrisLambdaTowerHeckeMultiplicity`. The
module `HarrisTaylorCMKottwitzIsolatingHeckeFunction` also defines the Hecke-projected
power-trace identity `CMHarrisKottwitzHeckeTraceAt … U ℓ lam s c v a P`:

- `N^i_λ` is a finite `K_λ`-module for `0 ≤ i ≤ 2(n − 1)`;
- there are a ring map `j : K_λ → ℂ` and `N` such that for all `k ≥ N`
  `∑_{i = 0}^{2(n − 1)} (−1)^i j(tr(h_λ ∘ Φ_v^k | N^i_λ)) = a · ∑_{roots z of P} z^k`, for
  the chosen geometric Frobenius `Φ_v` at `v`, with the roots of the image of `P` in
  `ℂ[X]` counted with multiplicity.

It proves `cmHarrisKottwitzAtPlaceTrace_of_heckeTraceAt`: under the degreewise projection,
`CMHarrisKottwitzHeckeTraceAt` at `v` gives `CMHarrisKottwitzAtPlaceTrace` at `v` with the
same `a` and `P`. The second step is the proposition of this module.

## The proposition

`RightFrame.CMHarrisKottwitzHeckeTraceStatement` has the binders of
`RightFrame.CMHarrisKottwitzFixedVectorPowerTraceStatement`: every nonzero element of `A`
is a unit; `3 ≤ n` or there is a real place other than the distinguished one; `ρ` is
irreducible over `K̄`; `π_f` is an admissible representation of `GG(A_f)` over `K`,
irreducible over `K̄`, with a nonzero vector fixed by the ordinary level
`(inverseOpposite U.obj).subgroup`. It adds `s`, `c : GG(A_f) → K` and a finite set `S₁`
of primes with `IsCMHarrisKottwitzIsolatingHeckeDatum … U πf s c S₁`. It asks for one
integer `a` and one finite set `S` of primes such that:

- (auxiliary places) for every `ℓ`, both derived-category instance families, every `λ`
  above `ℓ` and every finite set `T` of finite places of `ℚ`, there are a place `p ∉ T`
  with `ℓ ≠ p`, a place `v` of `F` above `p` and a monic `P ∈ K[X]` of positive degree
  with `P(0) ≠ 0` such that `CMHarrisKottwitzHeckeTraceAt` holds at `v` with `a` and `P`;
- (chart places) at every prime `p₀ ∉ S` satisfying the chart hypotheses (`F` unramified
  at `p₀`; an unramified chart `c'` whose level is the `p₀`-component of the ordinary
  level of `U`; `π_f ≅ π_{p₀} ⊗ π^{p₀}`), for every ring embedding `θ : ℂ → ℚ̄_{p₀}`,
  square root `sq` of `p₀` in `K̄` and `P` with
  `IsKottwitzFramePolynomial θ hΦ C.hodgeFunction (…) c' πp sq P`, every `ℓ`, both
  instance families and every `λ` above `ℓ ≠ p₀`, `CMHarrisKottwitzHeckeTraceAt` holds at
  `vθ` with `a` and `P`.

These are the two clauses of `RightFrame.CMHarrisKottwitzFixedVectorPowerTraceStatement`,
with `CMHarrisKottwitzAtPlaceTrace` replaced by `CMHarrisKottwitzHeckeTraceAt` for the given
`h`. The integer `a` and the set `S` may depend on `h`.

### Origin

For `p ∉ S_bad` and `ℓ ≠ p`, Kottwitz computes `tr(f^∞ × Φ_v^j; H_λ)` for `j ≥ 1` at every
place `v` above `p` (pp. 661–663):

- (5.1) (pp. 661–662): the Lefschetz–Kottwitz point count of *Points on some Shimura
  varieties over finite fields* (§§16–19) on the smooth projective model at `v`,
  simplified by the vanishing of `ℜ(I₀/ℚ)` (§2, Lemma 2, p. 658);
- (5.2) (pp. 662–663): Lemma 3.1 (p. 659) and the base-change fundamental lemma of Clozel
  and Labesse for `φ_j` and `f_j`, where `tr π_p(f_j) = tr(Φ_v^j; V(π_p, E_v))` for
  unramified `π_p` (p. 662);
- (5.3) (p. 663): Lemma 4.1 and the trace formula (4.1) (p. 660);
- (5.4)–(5.5) (p. 663): the spectral side is `∑_{π'_f} tr π'_f(f^p f_j) a(π'_f)`, and
  `tr π'_f(f^p f_j) = tr π'^p(f^p) tr π'_p(f_j)` vanishes unless `π'_p` is unramified. By
  Lemma 4.2 (p. 660), `a(π'_f) ≠ 0` puts `π'_f` among the constituents of the cohomology,
  so only `π'_f = π_f` remains, and `tr(f^∞ × Φ_v^j; H_λ) = a(π_f) tr(Φ_v^j; V(π_p, E_v))`,
  with `a(π_f)` defined on p. 657.

Clause 2 of the datum gives `f^∞ = f^p ⊗ 1_{K_p}` at every `p ∉ S₁` where the level is
`K^p K_p`. The trace of `f^∞` on `π'_f^K = (π'^p)^{K^p} ⊗ (π'_p)^{K_p}` is then the
trace of `f^p` on `(π'^p)^{K^p}` when `(π'_p)^{K_p}` is one-dimensional. Clause 1
gives trace `1` at `π_f`. Clause 3 gives trace `0` at other constituents. Thus the
computation uses any isolating datum, with `S` containing `S₁` and the primes
excluded by the good-reduction and hyperspecial conditions.

On the right side, the trace of `Φ_v^j` on `V(π_p, E_v)` is the `j`-th power sum of the
roots of `P(π_p, E_v)`. For the tower's Hecke action through `g ↦ op(g⁻¹)`, this is the
polynomial of `IsKottwitzFramePolynomial` of the ordinary component `π_{p₀}`, as explained
in `HarrisTaylorCMKottwitzPowerTraceReduction.md` in this directory. So the chart clause is
Kottwitz's (5.5) for `f^∞`. For the auxiliary clause, choose a place over a good prime
outside `T ∪ {ℓ}`. Kottwitz's polynomial `P(π_p, E_v)` descends to the coefficient
field for the absolutely irreducible unramified component (p. 657). The characteristic
polynomial of the invertible `Φ_v` on the positive-dimensional `V(π_p, E_v)` is monic
of positive degree with nonzero constant term.

The integer `a`. Kottwitz's (5.1) counts points on one copy of the canonical model:
*Points* (19.6) (p. 442) is the count for a single copy, and (19.5) is the count on the
whole moduli scheme, with the factor `|ker¹(ℚ, G)|`. The moduli scheme is the disjoint
union of `|ker¹(ℚ, G)|` copies of the canonical model, compatibly with the Hecke action
and the `λ`-adic sheaves (*Points*, §8, p. 400). The schemes of the Harris CM tower
represent the full moduli problem. Their complex points exhibit the copies described
by Harris–Taylor, III.1, p. 92. For the full moduli scheme the point-count expression
(19.5) carries the same factor into (5.5), giving `a = |ker¹(ℚ, G)| · a(π_f)`.
The Lean proposition asks for an integer `a`.

## Coefficient descent

The theorem `exists_polynomial_map_eq_of_eventual_rootPowerSum_mem_range` supplies the
algebraic step of the auxiliary clause. Suppose the monic polynomial `Q` splits over
a characteristic-zero Galois extension `Ω/K`, its constant term is nonzero, and its
root power sums belong to the image of `K` from some exponent onward. Then
`Q = P.map (algebraMap K Ω)` for a monic `P` of the same degree and with nonzero constant
term. For the auxiliary place, take `Q` to be the characteristic polynomial of
geometric Frobenius over `Ω`. Once the spherical trace formula expresses its power
sums as traces of Hecke operators over `K`, this lemma gives the polynomial over `K`
required in the statement. A complex realization of `Ω` extending the embedding of
`K` sends `Q` to the image of the same `P`.

The Lean proof transports the roots and their power sums under each `K`-automorphism
`σ` of `Ω`. The power sums of `Q.map σ` and `Q` agree from the given exponent onward
because `σ` fixes the image of `K`. Their roots are nonzero, so
`multiset_eq_of_eventual_powerSums_eq` identifies the root multisets. Monicity and
splitting give equality of the polynomials. The Galois fixed-field theorem now
places every coefficient in the image of `K`. `Polynomial.lifts_iff_coeff_lifts`
produces `P`, and injectivity of `algebraMap K Ω` gives its monicity, degree, and
nonzero constant term. This argument supplies the descent step in Kottwitz's
coefficient-field assertion on p. 657 once the trace values belong to that field.

## The reduction

`RightFrame.cmHarrisKottwitzFixedVectorPowerTrace_of_heckeTrace` proves
`RightFrame.CMHarrisKottwitzFixedVectorPowerTraceStatement.{wS, wR}` from
`CMHarrisKottwitzIsolatingHeckeFunctionStatement.{wS, wR}` and
`RightFrame.CMHarrisKottwitzHeckeTraceStatement.{wS, wR}`. Given the hypotheses, the first
proposition gives `s`, `c`, `S₁`, the datum and, in every degree, the finiteness of
`W^i(π_f)_λ` and the projection. The second proposition, applied to this datum, gives `a`
and `S`. Each clause of the target is the corresponding clause of the second proposition,
converted by `cmHarrisKottwitzAtPlaceTrace_of_heckeTraceAt` with the projection of the first.

## Sources

R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), 653–665, registered
`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799` (PDF page = printed
page − 652): §1, printed pp. 655–657 (the choice and normalization of `f^∞`, conditions
(a)–(c) and `S_bad`, `V(π_p, E_v)`, `a(π_f)`); §2, p. 658 (Lemma 2); §3, p. 659
(Lemma 3.1); §4, pp. 660–661 ((4.1), Lemmas 4.1 and 4.2); §5, pp. 661–663 (the choice of
`f^∞` giving `tr(Φ^j; W(π_f)_λ) = tr(f^∞ × Φ^j; H_λ)`, and (5.1)–(5.5)).

R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math.
Soc. 5 (1992), 373–444, registered `kottwitz-1992-points-shimura-finite-fields`,
SHA-256 `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`: §8, p. 400
(the moduli scheme as `|ker¹(ℚ, G)|` copies of the canonical model) and §§16–19, with
(19.5)–(19.6) on p. 442 (the point count used for (5.1)).

M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
Princeton University Press (2001), registered
`harris-taylor-2001-geometry-cohomology-simple-shimura`, SHA-256
`5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`: III.1, printed p. 92
(`X_U(ℂ)` as `# ker¹(ℚ, G_τ)` copies), and III.2, printed pp. 94–96 (right translation of
frames and the Hecke action).

The proposition transcribes these sources onto the Library's objects. The reduction is an
internal derivation and adds no mathematical claim beyond them.
