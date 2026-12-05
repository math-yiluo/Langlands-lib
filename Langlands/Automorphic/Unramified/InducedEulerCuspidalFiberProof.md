# Cuspidal classes with the same induced Euler polynomials are Galois conjugate: proof

`Langlands.Automorphic.Unramified.inducedEulerCuspidalFiber` proves
[`InducedEulerCuspidalFiberStatement`](InducedEulerCuspidalFiberStatement.md) at all three of
its universes `uF`, `uE` (the number fields `F` and `E`) and `uW` (the local-factor carriers of
the two presentations). This is Henniart–Herb 1995, §8.11, Lemma (printed p. 177), for an
arbitrary finite Galois extension `E/F`.

The data are a finite Galois extension `E/F` of number fields with
`CompactSpace (AdeleQuotient E)`, cuspidal operator realizations `T` and `T'` of `GL_{q+1}` over
`E`, and spectral presentations `P` and `P'` of them. The hypothesis is that, at almost every
finite place `v` of `F`, both spectral systems are defined at every place of `E` above `v` and
their induced Euler polynomials (`SpectralSystem.inducedEulerPolynomial`) at `v` agree. The
conclusion is `T.isoClass.IsGaloisConjugate σ T'.isoClass` for some `σ ∈ Gal(E/F)`.

Henniart–Herb deduce the lemma from a cuspidal representation `Π` of `GL_{(q+1)[E:F]}` over `F`
with the induced unramified components, using the pole of `L^S(Π × Π̃, s)` at `s = 1`. The proof
here assumes no such `Π`. It follows the route through Jacquet–Shalika's classification by Euler
products (Jacquet–Shalika 1981, Theorem 4.4) described in the statement's Markdown. Restricted to
a place `w` of `E` above `v`, an induced unramified parameter is the sum of the Galois conjugates
of the parameters above `v`. So the two Galois orbits `{T^σ}` and `{T'^σ}`, viewed as finite
families of cuspidal classes over `E`, have the same Euler data at almost every place of `E`.
Euler constituent recovery then matches the two orbits term by term, and the term of the
identity automorphism gives the conjugating element. The proof does not use automorphic
induction or a Langlands correspondence.

## Inputs from the Library

- `cuspidalSpectralRigidity` (module
  `Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof`) proves
  `CuspidalSpectralRigidityStatement`. The proof uses its third component,
  `CuspidalEulerConstituentRecoveryStatement`, over the field `E` at the local-factor universe
  `uW`. Let `c : Fin p → PositiveRankCuspidalClass E` and `d : Fin p' → PositiveRankCuspidalClass E`
  be finite families with attached spectral systems (`PositiveRankCuspidalClass.HasSpectralSystem`).
  If the direct sums of the systems (`SpectralSystem.finiteSum`) have the same Euler polynomials
  at almost every place (`SameEulerPolynomials`), then there is a bijection `π : Fin p ≃ Fin p'`
  with `c i = d (π i)` for every `i`.
- `CuspidalSpectralPresentation.arithmeticComap` (module
  `Langlands.Automorphic.CuspidalArithmeticSpectralTransportProof`) pulls a presentation back
  along a ring isomorphism of number fields, keeping the local-factor universe. For `σ ∈ Gal(E/F)`
  the pullback of `P` along `σ⁻¹` presents the conjugate class
  `IsoClass.galoisConj σ T.isoClass` (module
  `Langlands.Automorphic.OperatorArithmeticTransportClasses`). Its Euler polynomial at a place `w`
  of `E` is by definition the Euler polynomial of `P` at the place `finitePlaceEquiv σ w`, whose
  prime ideal is `σ⁻¹(w)`.
- `placeOrbit w σ` (module `Langlands.Automorphic.Unramified.WeakInductionOrbitRestriction`) is
  that place `finitePlaceEquiv σ w`, as a place above the same place `v` of `F`
  (`FinitePlacesAbove E v`).
- `HeckeCharacter.inertiaDeg_finitePlaceEquiv_algEquiv` (module
  `Langlands.Global.Arithmetic.CyclicNormKernelUnramifiedOrderProof`): an automorphism of `E` over
  `F` preserves the residue degree over `F` of a place of `E`. Mathlib's
  `Algebra.IsInvariant.exists_smul_of_under_eq` gives transitivity of `Gal(E/F)` on the primes
  above a given prime of `𝓞 F`.
- `tendsto_under_cofinite` (module `Langlands.Global.AdelicFunctoriality.Inclusion`): only
  finitely many places of `E` lie above any finite set of places of `F`.
- `SpectralSystem.finiteSum_sameEulerPolynomials_iff` (module
  `Langlands.Representation.Unramified.SpectralSystem`): the Euler polynomial of a finite direct
  sum of spectral systems at a place is the product of the Euler polynomials of the summands.
- `PositiveRankCuspidalClass.ofFixedRank_injective`, `IsoClass.galoisConj_one`,
  `IsoClass.galoisConj_mul` and `IsoClass.isGaloisConjugate_iff`.

## Step 1: places above a place of `F`

Fix a finite place `v` of `F` and a place `w` of `E` above it. The module proves four facts
about the orbit map `σ ↦ placeOrbit w σ` from `Gal(E/F)` to the places above `v`.

- It is compatible with multiplication and the identity:
  `placeOrbit w (σ * τ) = placeOrbit (placeOrbit w σ) τ` and `placeOrbit w 1 = w`. These are
  restatements of `finitePlaceEquiv_trans` and `finitePlaceEquiv_refl`. The Library proves the
  same facts as private lemmas of `WeakInductionOrbitRestriction`, so this module proves them
  again.
- It is surjective. Given a place `q` above `v`, `Algebra.IsInvariant.exists_smul_of_under_eq`
  gives `σ` with `w = σ • q` as prime ideals, and then `placeOrbit w σ = q`.
- All places above `v` have the same residue degree `f` over `F`: write `q = placeOrbit w σ` and
  apply `HeckeCharacter.inertiaDeg_finitePlaceEquiv_algEquiv`.
- Every fibre of the orbit map has as many elements as the stabilizer
  `N = #{σ | placeOrbit w σ = w}`. If `placeOrbit w g = q`, then `σ ↦ σ * g⁻¹` and `σ ↦ σ * g`
  are inverse bijections between the fibre over `q` and the stabilizer
  (`Finset.card_nbij'`). Grouping a product over `Gal(E/F)` by fibres
  (`Finset.prod_fiberwise_of_maps_to`) therefore gives, for any function `a` of the places above
  `v` with values in a commutative monoid,
  `∏_σ a (placeOrbit w σ) = (∏_{q | v} a q) ^ N`.

## Step 2: undoing the substitution `X ↦ X ^ f`

Let `t` and `t'` be spectral systems on the finite places of `E` that are defined at every place
above `v`, with equal induced Euler polynomials at `v`. By definition the induced Euler
polynomial is `∏_{q | v} (Euler polynomial of t at q)(X ^ f(q|v))`. All residue degrees above
`v` equal `f = f(w|v)` (Step 1), and `f > 0` (`Ideal.inertiaDeg_pos`). Substituting `X ^ f` for
`X` is the ring homomorphism `Polynomial.expand ℂ f` (`Polynomial.expand_eq_comp_X_pow`), so the
induced Euler polynomial is the image under `expand ℂ f` of the product of the Euler polynomials
above `v`. Since `expand ℂ f` is injective for `f > 0` (`Polynomial.expand_injective`),
`∏_{q | v} P_q(t) = ∏_{q | v} P_q(t')`, where `P_q(t)` is the Euler polynomial of `t` at `q`.

## Step 3: the two Galois orbits

Let `k = #Gal(E/F)` and fix an enumeration `e : Fin k ≃ Gal(E/F)`. For `i : Fin k` let `c i`
and `d i` be the positive-rank classes (`PositiveRankCuspidalClass.ofFixedRank`) of
`IsoClass.galoisConj (e i) T.isoClass` and `IsoClass.galoisConj (e i) T'.isoClass`. Let `s i`
and `t i` be the spectral systems of the pullbacks of `P` and `P'` along `(e i)⁻¹`
(`CuspidalSpectralPresentation.arithmeticComap`). The pulled-back presentations themselves
witness `HasSpectralSystem (c i) (s i)` and `HasSpectralSystem (d i) (t i)` at the universe
`uW`.

## Step 4: equal Euler polynomials of the orbit sums

By `SpectralSystem.finiteSum_sameEulerPolynomials_iff` it suffices to show that at almost every
finite place `w` of `E` where all the systems are defined, `∏_i P_w(s i) = ∏_i P_w(t i)`. The
hypothesis holds for all `v` outside a finite set of places of `F`. By `tendsto_under_cofinite`
it then holds at `v = w.under (𝓞 F)` for all but finitely many `w`. Fix such a `w`, viewed as a
place above `v`. By the definition of the pullback, `P_w(s i)` is the Euler polynomial of
`P.spectralSystem` at `placeOrbit w (e i)`. Reindexing along `e` and applying Steps 1 and 2:

```
∏_i P_w(s i) = ∏_σ P_{placeOrbit w σ}(P) = (∏_{q | v} P_q(P)) ^ N
             = (∏_{q | v} P_q(P')) ^ N = ∏_σ P_{placeOrbit w σ}(P') = ∏_i P_w(t i).
```

## Step 5: matching the orbits

Euler constituent recovery (the third component of `cuspidalSpectralRigidity`, over `E` at the
universe `uW`) gives a bijection `π` of `Fin k` with `c i = d (π i)` for every `i`. Take
`i₀ = e⁻¹(1)`. Since both classes have rank `q + 1`, `PositiveRankCuspidalClass.ofFixedRank_injective`
turns `c i₀ = d (π i₀)` into `galoisConj 1 T.isoClass = galoisConj τ T'.isoClass` with
`τ = e (π i₀)`, and `galoisConj_one` reduces the left side to `T.isoClass`. With
`σ = τ⁻¹`, `galoisConj_mul` and `galoisConj_one` give
`galoisConj σ T.isoClass = galoisConj (τ⁻¹ * τ) T'.isoClass = T'.isoClass`, which is
`T.isoClass.IsGaloisConjugate σ T'.isoClass` by `isGaloisConjugate_iff`.

## Sources

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean fields)*,
Duke Math. J. 78 (1995), 131–192, §8.11, Lemma (printed p. 177). H. Jacquet and J. A. Shalika,
*On Euler products and the classification of automorphic forms II*, Amer. J. Math. 103 (1981),
777–815, Theorem 4.4.
