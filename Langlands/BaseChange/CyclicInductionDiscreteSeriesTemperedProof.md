# Proof of `CyclicInductionDiscreteSeriesTemperedStatement`

The module `Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedProof` proves

`theorem cyclicInductionDiscreteSeriesTempered :
  CyclicInductionDiscreteSeriesTemperedStatement.{u, v, uV, uW}`

with the universes `u` of `F`, `v` of `E`, `uV` of the space of `π` and `uW` of the space of `τ`
independent. This is Corollary 2 of Henniart–Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), 5.3 (printed p. 152). Let `E/F` be a cyclic
extension of nonarchimedean local fields of characteristic zero, of degree `d`, with generator `σ₀`, and let `κ` be a
character of `F^×` with kernel the norm subgroup of `E^×`. If `π` is an irreducible admissible
representation of `GL_{md}(F)` that is a `κ`-lift
(`IsKappaLift b κ σ₀ e₀ τ hτ.isAdmissible π hπ A c`) of an irreducible square-integrable
representation `τ` of `GL_m(E)`, then `π` is tempered (`IsTemperedRep π`). The page of
`Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedStatement` states the proposition in
detail.

## Proof

The proof is a single application of the reduction
`cyclicInductionDiscreteSeriesTempered_of_elliptic` (module
`Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedEllipticReduction`), which proves

`CyclicInductionDiscreteSeriesLiftStatement → CyclicInductionKappaLiftEllipticStatement →
  CyclicInductionKappaEllipticGenericTemperedStatement →
  CyclicInductionDiscreteSeriesTemperedStatement`

at the same universes. Three Library theorems supply its premises.

1. **Lift existence** follows from Henniart–Herb Theorem 8.1 (A)(i). The theorem
   `cyclicInductionDiscreteSeriesLift` (module `Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftProof`)
   proves `CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, uW}`. Every irreducible
   square-integrable `τ` has an irreducible, unitarizable and generic `κ`-lift `π'` on a space in
   universe `uV`.
2. **`κ`-ellipticity** follows from (3.11) and Proposition 5.2 in the first step of
   the proof of Corollary 2. The theorem `cyclicInductionKappaLiftElliptic` (module
   `Langlands.BaseChange.CyclicInductionKappaLiftEllipticProof`) proves
   `CyclicInductionKappaLiftEllipticStatement.{u, v, uV, uW}`. For every Haar measure on
   `GL_{md}(F)`, the twisted distribution of a `κ`-lift of `τ` is nonzero on some Schwartz–Bruhat
   function supported in the regular elliptic set.
3. **Temperedness of `κ`-elliptic representations** follows from the lemma and Corollary 1
   of 5.3 together with unitarizability. The theorem `cyclicInductionKappaEllipticGenericTempered` (module
   `Langlands.BaseChange.CyclicInductionKappaEllipticGenericTemperedProof`) proves
   `CyclicInductionKappaEllipticGenericTemperedStatement.{u, v, uV}`. An irreducible admissible,
   unitarizable and generic representation with a `κ`-intertwiner whose twisted distribution is
   nonzero on an elliptically supported function is tempered.

Inside the reduction, lift existence gives `π'`. Uniqueness of `κ`-lifts
(`cyclicInductionKappaLiftUnique`, Henniart–Herb 3.11, Corollary) gives an equivalence `π' ≅ π`.
Steps 2 and 3, applied to `π'`, show that `π'` is tempered, and temperedness passes to `π` along
the equivalence. Thus unitarizability and genericity
are needed only for `π'`, where lift existence provides them.
