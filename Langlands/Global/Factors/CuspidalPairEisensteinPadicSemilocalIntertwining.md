# The semilocal block-swap integral through Shahidi's operators

The module `Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalIntertwining` identifies
the semilocal block-swap integral of a cuspidal-pair section over a finite set `S` of finite
places with a finite sum of multilinear functionals evaluated at the values of Shahidi's p-adic
intertwining operators on local source sections. It is the version for finitely many places of
`Langlands.Global.Factors.CuspidalPairEisensteinPadicIntertwining`, and its declarations live in
the namespace `Langlands.Global.CuspidalPairEisenstein.Semilocal`.

## The semilocal base point and the kernel

Write `N = r + t + 2`, `m = r + 1`, `n = t + 1`. For an adelic `n × m` matrix `Z` and
`g ∈ GL_N(𝔸)`, `padicBlockSwapSemilocalAway S Z g` is the base point `w u'(Z) g` of the
block-swap cell (`openCellWeyl F r t * openCellUnipotent F r t Z * g`) with its components at
the places of `S` replaced by the identity: it is `w u'(Z) g` times the matrix supported at `S`
(`semilocalAt`) with the inverse components there. `comp_padicBlockSwapSemilocalAway` says that
its component at every `v ∈ S` is the identity.

`blockSwapTwistedKernel_localMatricesHom` is the semilocal analogue of
`blockSwapLocalFiber_eq_twisted_blockAt`: for a family `X = (X_v)_{v ∈ S}` of local matrices,

`blockSwapTwistedKernel φ s g (localMatricesHom r t S X + Z)
  = twisted φ s (blockSemilocal r t S (fun v => w u'(X_v) y_v) * padicBlockSwapSemilocalAway S Z g)`,

where `y_v = padicBlockSwapPoint v Z g` is the component of `u'(Z) g` at `v` and `w`, `u'` are
Shahidi's `blockWeyl` and `intertwiningUnipotent` over `F_v`. It is proved component by component
(`adelic_ext`): `localMatricesHom r t S X` has archimedean component `0`
(`localMatricesHom_fst`) and component `X_v` at `v ∈ S` and `0` at the other finite places
(`matrixComponent_localMatricesHom`).

## The main statement

Let `μ = (μ_v)_{v ∈ S}` be additive Haar measures on the local `n × m` matrices.
`PadicSemilocalBlockSwapIntertwiningStatement D Dd S μ φ` says: there is `a : ℝ` such that for
every `s` with `a < Re s`, every `g` and every `Z` for which
`X ↦ blockSwapTwistedKernel φ s g (localMatricesHom r t S X + Z)` is integrable for
`Measure.pi fun v : S => localBlockSwapMeasure r t v`, there are `d : ℕ`, sections `f j v` in the
convergence domain `shahidiSourceDomain … (μ v)` of Shahidi's operator `A_v(s)` at each `v ∈ S`,
and multilinear functionals `Λ j` on the family `(π_v ⊗ π'_v)_{v ∈ S}` (`PairSpace D Dd v`), such
that

1. for every family `y = (y_v)_{v ∈ S}`,
   `twisted φ s (blockSemilocal r t S y * padicBlockSwapSemilocalAway S Z g)
     = (∏_{v ∈ S} determinantTwist v s (y_v)) · ∑_j Λ_j ((shahidiSourceEval (f j v) (y_v))_v)`;
2. `blockSwapSemilocalIntegral r t S φ s g Z
     = (∏_{v ∈ S} determinantTwist v s (y_v) · padicBlockSwapMeasureRatio v μ_v)
       · ∑_j Λ_j ((pairFlip.symm (shahidiTargetEval (A_v(s) (f j v)) (y_v)))_v)`
   with `y_v = padicBlockSwapPoint v Z g`.

The same `f` and `Λ` serve in both parts. `padicBlockSwapMeasureRatio v μ_v` is the ratio of the
volume-one measure `localBlockSwapMeasure r t v` to `μ_v`.

`padicSemilocalBlockSwapIntertwining` proves the statement for every cuspidal-pair section `φ`
(`IsSection T T' φ`) with `HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ`,
under the following hypotheses at every `v ∈ S`: the local factors `D.localFactor v` and
`Dd.localFactor v` are admissible and simple, and `ShahidiIntertwiningConvergenceStatement` holds
for the canonical p-adic data at `v` (the hypotheses of `padicBlockSwapIntertwining` at one
place). Only the integrability of the whole semilocal integrand is assumed; no integrability of
individual terms (one `j`, or one place with the others fixed) is assumed or used. The
integrability of the whole integrand gives the integrability of the summed multilinear integrand
(step 3), and Fubini's theorem then gives the almost-everywhere integrability of its summed fibers
and the integrability of the summed outer integrand that the finite evaluation laws need (step 5).

## Proof

1. *Half-plane.* At each `v ∈ S`, the convergence statement, admissibility and simplicity give
   `a_v` such that the convergence domain of `A_v(s)` for `μ_v` is everything when
   `a_v < Re s` (any additive Haar measure is a multiple of the product Haar measure used in the
   convergence statement). The module takes `a = ∑_{v ∈ S} |a_v|`.
2. *Pointwise expansion.* `exists_padic_semilocal_sections`
   (`CuspidalPairEisensteinPadicSemilocalSection`) applied to the base point
   `padicBlockSwapSemilocalAway S Z g`, whose components at `S` are the identity, gives `d`, `f`
   and `Λ` with part 1; the sections lie in the convergence domains by step 1.
3. *The integrand.* By `blockSwapTwistedKernel_localMatricesHom`, part 1 and
   `determinantTwist_blockSwap` (the determinant character is constant along `w u'(x) y`), the
   integrand at `X` is `c · ∑_j Λ_j ((shahidiSourceEval (f j v) (w u'(X_v) y_v))_v)` with
   `c = ∏_{v ∈ S} determinantTwist v s (y_v) ≠ 0`. So the multilinear sum is integrable and its
   integral is `c⁻¹` times the semilocal integral.
4. *One place.* At each `v ∈ S` the finite evaluation law holds for the measure
   `localBlockSwapMeasure r t v`: if `x ↦ ∑_j Λ'_j (shahidiSourceEval (e_j) (w u'(x) y_v))` is
   integrable, its integral is `∑_j Λ'_j (ρ_v · pairFlip.symm (shahidiTargetEval (A_v(s) e_j) y_v))`,
   `ρ_v = padicBlockSwapMeasureRatio v μ_v`. This is `shahidiIntertwining_eval_finset` for `μ_v`
   after writing `localBlockSwapMeasure r t v = ρ_v • μ_v` (`localBlockSwapMeasure_eq_smul`).
5. *Finitely many places.* `integral_sum_multilinear_pi` of
   `Langlands.Analysis.MultilinearFiniteEvaluation` combines the laws of step 4 over the product
   measure by Fubini's theorem, which needs only the integrability of the summed integrand from
   step 3: for almost every value of the other coordinates, the summed integrand is integrable in
   one coordinate, and its integral in that coordinate, again a sum of multilinear expressions, is
   integrable in the other coordinates. The laws of step 4 thus apply one place at a time. Since each `Λ_j` is multilinear, the factors `ρ_v` come out as
   `∏_{v ∈ S} ρ_v`, which gives part 2.

## Provenance

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup. (4)
22 (1989), 605–674, normalize global intertwining operators by products of local factors in
§II.1 (pp. 643–644); in the paragraph immediately before Lemma III.1 (p. 650) they fix a finite
set of places outside which the data are unramified and the sections invariant, and express the
operator at the remaining places as the finite product of the local intertwining operators. The
theorem here is the finite-place part of that product description for two blocks, in the
Library's coordinates: the semilocal block-swap integral over the finite places of `S`, for any
section with finite slice span and any base point, equals the local operators applied
simultaneously at the places of `S` to one finite family of source sections, read through
multilinear functionals of the local factors. The local operators are the intertwining integrals
(0.1), p. 72, of F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures
for GL(n)*, Amer. J. Math. 106 (1984), 67–111, in the Library's smooth normalized source model
`PadicSourceSpace` (half modulus and determinant twists `|det|^{±s/2}`, exponents `(s + n)/2` and
`-(s + m)/2`); the comparison with the printed exponents of pp. 67 and 72, based on Shahidi's
Lemma 2.2, p. 84, is recorded in the Markdown page of `Langlands.Representation.Shahidi.Induction`.
The proof is derived: it combines the pointwise expansion of
`CuspidalPairEisensteinPadicSemilocalSection` with the one-place evaluation law
`shahidiIntertwining_eval_finset` and the Fubini iteration of
`Langlands.Analysis.MultilinearFiniteEvaluation`.
