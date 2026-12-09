# Cuspidal weak-induction globalization of a discrete-series `κ`-lift from the fibre trace identity

The module `Langlands.BaseChange.CyclicInductionDiscreteSeriesWeakInductionGlobalizationReduction`
proves that the global realization used by Henniart–Herb in §8.14,
`CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement`, follows from the trace
identity on one Hecke fibre, `CyclicInductionDiscreteSeriesFibreTraceIdentityStatement`
(§§8.2–8.10 in an adapted form). Every other input is a proved theorem of the Library.

## Statement

`CyclicInductionDiscreteSeriesWeakInductionGlobalizationReductionStatement.{u, v, uV, uW}` is the
implication

```
CyclicInductionDiscreteSeriesFibreTraceIdentityStatement.{u, v, uW} →
  CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement.{u, v, uV, uW}
```

The universes are those of the base field `F` (`u`), the extension field `E` (`v`), the space of
the `κ`-lift `π` of `GL_{(r+1)d}(F)` (`uV`) and the space of the discrete series `τ` of
`GL_{r+1}(E)` (`uW`). The theorem
`cyclicInductionDiscreteSeriesWeakInductionGlobalization_of_fibreTraceIdentity` proves the
implication at all four universe parameters. It uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

The hypothesis and the conclusion, both in the Library:

- `CyclicInductionDiscreteSeriesFibreTraceIdentityStatement` (module of the same name under
  `Langlands.BaseChange`). The setting is a cyclic extension `E/F` of degree `d` of
  `p`-adic fields globalized at a finite place `v₀` of a cyclic extension `L/K` of number
  fields. The unique place `w₀` of `L` above `v₀` comes with `θ : E ≃ L_{w₀}`. Given a
  square-integrable irreducible `τ` of `GL_{r+1}(E)` and `n + 1 = (r+1)d`, the statement gives
  Haar measures `μG` and `μH`, and a cuspidal `T` over `L` whose presentation `P` has irreducible
  admissible components and component `τ` at `w₀`. It also gives pairwise non-isomorphic cuspidal
  `ρ i` (`i : I`) over `L` with the induced Euler polynomials of `T` at almost all places of `K`,
  among which is every Galois conjugate of `T`, and coefficients `a i` equal to `a₀ ≠ 0` on the
  conjugates of `T`. Finally it gives pairwise non-isomorphic cuspidal `Ξ j` (`j : J`) of
  `GL_{n+1}` over `K` that are arithmetic weak inductions of `P`, with irreducible admissible
  components, `κ`-intertwiners `A j` at `v₀` and coefficients `c j`. On every regularly
  supported `κ`-matching pair `(φ', f)` for `μG`, `μH`, the sums
  `∑ i, a i · tr ρ_{i,w₀}(f)` and `∑ j, c j · tr(Ξ_{j,v₀}(φ') ∘ A j)` converge to the same value.
- `CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement` (module of the same name
  under `Langlands.BaseChange`). It concludes that for an irreducible admissible `κ`-lift `π` of
  such a `τ` there are cuspidal `S` over `K` and `T` over `L` with presentations whose components
  are irreducible and admissible. The class of `S` is a weak induction of the class of `T`, the
  component of `S` at `p` is `π` and the component of `T` at `q` is `τ`, both read through the
  given field isomorphisms.

## Inputs proved in the Library

- `inducedEulerCuspidalFiber` (`Langlands.Automorphic.Unramified.InducedEulerCuspidalFiberProof`):
  cuspidal classes over `L` with the same induced Euler polynomials at almost all places of `K`
  are conjugate under `Gal(L/K)` (Henniart–Herb, Lemmas 8.11 and 8.13).
- `cyclicInductionGaloisTraceInvariance` (`Langlands.BaseChange.CyclicInductionGaloisTraceInvariance`):
  on a test `f` that `κ`-matches some function, `τ ∘ GL_{r+1}(σ₀^k)` and `τ` have the same trace
  (§4.4, Remark 2).
- `cyclicInductionDiscreteSeriesTraceNonvanishing`
  (`Langlands.BaseChange.CyclicInductionDiscreteSeriesTraceNonvanishing`): `τ` has nonzero trace
  on some regularly supported transfer-compatible `f` (§8.12).
- `cyclicInductionRegularTransfer` (`Langlands.BaseChange.CyclicInductionRegularTransferProof`):
  such an `f` has a regularly supported `κ`-matching `φ'` (Theorem 3.8 (ii)).
- `weakInductionUniqueness_of_cuspidalEulerConstituentRecovery`
  (`Langlands.Automorphic.Unramified.WeakInductionUniqueness`) applied to the third component of
  `cuspidalSpectralRigidity` (`Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof`):
  two cuspidal weak inductions of the same class are equal.
- `cyclicInductionKappaLiftUnique` (`Langlands.BaseChange.CyclicInductionKappaLiftUniqueProof`):
  two irreducible admissible `κ`-lifts of the same `τ` are isomorphic (§3.11, Corollary).
- `areKappaMatching_of_smul_measures`, `exists_eq_smul_of_isHaarMeasure`,
  `distribution_smul_measure` and `twistedDistribution_smul_measure`, for rescaling Haar measures.

## Proof

The fibre trace identity is applied at `v₀ = p`, `w₀ = q`, with `n + 1 = (r+1)d` reversed from
the hypothesis `hn`. Its `θ` is the `θ` of the conclusion. `T` and its presentation `P` give the
`L`-side of the conclusion directly: `rankFieldMap rfl θ` is the entrywise map along `θ` by
definition.

1. *The completion of `σK` corresponds to `σ₀`.* The hypothesis on `ψ` and
   `tensorUniqueCompletion_congr` give `θ (σ₀ x) = σ_q (θ x)`, where
   `σ_q = uniquePlaceCompletionAutEquiv q hq σK`, and by induction the same identity for
   `σ₀^k` and `σ_q^k`.
2. *The `ρ i` are Galois conjugates of `T`, and `I` is finite.* By `inducedEulerCuspidalFiber`
   each `ρ i` is the conjugate of `T` by some `g i ∈ Gal(L/K)`. The class of the conjugate by a
   fixed automorphism is unique (`IsoClass.IsArithmeticTransport.target_unique`), and the classes
   of the `ρ i` are pairwise distinct. So `i ↦ g i` is injective and `I` is finite, because
   `Gal(L/K)` is finite.
3. *Each trace on the left equals `tr τ(f)`.* `Gal(L/K)` is generated by `σK⁻¹` and finite, so
   `g i = (σK⁻¹)^k` for some natural number `k`. The private lemma `localOrbitEquivOfConjugate`
   uses step 1 and `nonempty_localComponent_equiv_of_galoisConjugate`. It shows that the
   component of `ρ i` at `q`, read through `θ`, is isomorphic to `τ ∘ GL_{r+1}(σ₀^k)`.
   Isomorphic admissible representations have the same character
   (`Character.distribution_eq_of_equiv`), and the Galois trace invariance gives `tr τ(f)` on
   every matching pair. Since `a i = a₀`, the left side of the identity is
   `|I| · a₀ · tr τ(f)`. Here `|I| ≠ 0`, since the conjugate of `T` by `1` is among the `ρ i`.
4. *`J` has at most one element.* Every `Ξ j` is a weak induction of `T`
   (`isWeakInductionOf_isoClass_iff`). By the uniqueness of weak induction all `Ξ j` have the
   same class, and the classes are pairwise distinct.
5. *`J` is not empty.* The local nonvanishing gives `f₀` with `tr τ(f₀) ≠ 0`, and the regular
   transfer gives a matching `φ₀` for `μG`, `μH`. On `(φ₀, f₀)` the left side
   `|I| · a₀ · tr τ(f₀)` is nonzero, while an empty right side sums to `0`. Fix `j₀ ∈ J`. The
   right side of the identity is then the single term `c j₀ · tr(Ξ_{j₀,p}(φ') ∘ A j₀)`. So
   `c j₀ · tr(Ξ_{j₀,p}(φ') ∘ A j₀) = |I| · a₀ · tr τ(f)` on all matching pairs for `μG`, `μH`.
   On `(φ₀, f₀)` this gives `c j₀ ≠ 0`.
6. *Rescaling.* Let `C = |I| · a₀ / c j₀ ≠ 0`. Any Haar measures are `s • μG` and `t • μH` with
   `s, t ≠ 0`. A pair matching for them gives the pair `(s • φ', t • f)` matching for `μG`, `μH`
   (`areKappaMatching_of_smul_measures`). Both traces scale linearly with the measure, so
   `tr(Ξ_{j₀,p}(φ') ∘ A j₀) = C · tr τ(f)` for all Haar measures. Thus the component `π'` of
   `Ξ j₀` at `p`, read on `GL_{(r+1)d}(F)` through `φ⁻¹` and the relabelling of rows and columns,
   with intertwiner `A j₀` and constant `C`, satisfies `IsKappaLift`.
7. *Identification with `π`.* `π'` is irreducible because the component of `Ξ j₀` at `p` is
   irreducible and `π'` is its pullback along a surjective group homomorphism
   (`Clifford.isIrreducible_comp_iff_of_surjective`). By the uniqueness of `κ`-lifts `π'` is
   isomorphic to `π`. The private lemma `rankFieldMap_eq_map_comp_reindex` identifies
   `rankFieldMap hn φ.symm` with the relabelling followed by the entrywise map. So `π'` is the
   component of `Ξ j₀` at `p` read through `rankFieldMap hn φ.symm`. The conclusion holds with
   `S = Ξ j₀`, its presentation `D j₀`, and `T` with `P`.

## Private lemmas

- `rankFieldMap_eq_map_comp_reindex` and `rankFieldMap_surjective`: for `h : a = b` and a ring
  isomorphism `e`, `rankFieldMap h e` equals the entrywise map `e` composed with the relabelling
  along `finCongr h.symm`, and it is surjective.
- `equivCompHom`: precomposition of an equivalence of representations with a group homomorphism.
- `localOrbitEquivOfConjugate`: step 3 above.

## Source

G. Henniart and R. Herb, *Automorphic induction for `GL(n)` (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192 (PDF page = printed page − 130): Theorem 3.8
(printed p. 142); 3.11, Corollary (printed pp. 144–146); §4.4, Remark 2 (printed p. 149);
§§8.2–8.10 (printed pp. 173–177); Lemma 8.11 (printed p. 177); §8.12 (printed p. 178);
Lemma 8.13 (printed pp. 178–179); §8.14 (printed p. 180). In §8.14 Henniart–Herb use that a
discrete series `τ_{v₀}` and its `κ`-lift `π_{v₀}` are the components at `v₀` of a cuspidal
representation of `GL(m)` over the global extension and of a cuspidal representation of
`GL(md)` over the global base field that correspond by unramified automorphic induction at
almost all places, as constructed in §§8.2–8.13. This module derives that
realization, for a specified `κ`-lift `π`, from the fibre trace identity.
