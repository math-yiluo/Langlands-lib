# The induced complex-place parameters of a one-place child: proof

`Langlands.Global.Harris.proposition48AuxiliaryChildComplexParameters` proves
`Proposition48AuxiliaryChildComplexParametersStatement` at universes `uF uV`.
It assumes the statement's four premises:

- totally complex prime isobaric base change, `hBC`;
- the totally complex complex-place compatibility, `hB7`;
- the totally complex Hecke-family endpoint, `hEnd`;
- totally complex Euler constituent recovery, `hEuler`.

Let `R` be valid at a parity `b`, and let `S` be a cuspidal realization over
`R.E` with unitary central character weakly inducing `R.ξ`. The proof shows
that `S` has, at every complex place `v` of `R.E`, the parameters of the
representation induced from `R.ξ`.

## Auxiliary results

Field theory, for `E ⊆ E' ⊆ L`:

- `mem_range_restrictScalarsHom_of_forall`: an element of `Gal(L/E)` fixing
  the image of `E'` lies in the image of `Gal(L/E')`.
- `exists_algEquiv_apply_algebraMap`: let `L/E` be normal and `E'/E` finite.
  Let `τ : E' →+* ℂ` agree on `E` with `ψ : L →+* ℂ`. Then `τ = ψ ∘ g` on `E'`
  for some `g ∈ Gal(L/E)`. Write `x ↦ ι(x)` for the embedding `E' → L`. The
  minimal polynomial of `x ∈ E'` over `E` splits in `L` (`Normal.splits`,
  `minpoly.algebraMap_eq`), and `τ(x)` is a root of its image under `ψ`. So
  `τ(x)` is in the range of `ψ` (`Polynomial.Splits.mem_range_of_isRoot`). The
  chosen preimages form an `E`-algebra map `E' → L`, by injectivity of `ψ`.
  `AlgHom.liftNormal` extends it to the required automorphism.
- `cosetEmbedding ψ ρ i` is the embedding `ψ ∘ (ρ i)⁻¹ ∘ ι` of `E'`. All of
  these restrict to `ψ` on `E` (`cosetEmbedding_comp`).
- `cosetEmbedding_injective`: suppose `ρ` is a family of right coset
  representatives of `Gal(L/E')` in `Gal(L/E)` (`IsRightCosetFamily`). If two
  coset embeddings agree, then `ρ j ∘ (ρ i)⁻¹` fixes the image of `E'`, so
  `i = j` by uniqueness of the coset.
- `exists_cosetEmbedding_eq`: for `L/E` normal, every embedding of `E'` that
  agrees with `ψ` on `E` is a coset embedding. Write it as `ψ ∘ g` on `E'`. If
  `g⁻¹ = h ∘ ρ i` with `h` fixing the image of `E'`, then `(ρ i)⁻¹ = g ∘ h`
  agrees with `g` on that image.

Places:

- `cosetPlace v ψ hψ ρ i` is the place of `E'` of the `i`-th coset embedding.
  Here `ψ` extends the selected embedding of the complex place `v` of `E`, so
  this place lies over `v`.
- `cosetPlace_bijective`: the coset places enumerate the places of `E'` above
  `v`. For injectivity, two coset embeddings with the same place are equal or
  conjugate. A conjugate pair would make the nonreal embedding of `v` equal to
  its conjugate, so they are equal and `cosetEmbedding_injective` applies. For
  surjectivity, a place `w` above `v` has an embedding `τ` with `mk τ = w`
  that extends the selected embedding of `v`
  (`InfinitePlace.LiesOver.embedding_comp_eq_or_conjugate_embedding_comp_eq`).
  By `exists_cosetEmbedding_eq`, `τ` is a coset embedding.
- `List.flatten_ofFn_singleton`: concatenating the singletons of a finite family
  gives the family.

## The main proof

1. **Tower.** Validity gives `IsNormalClosure R.E R.E' R.L`, so `L/E` is
   normal and Galois. It also gives a unique place of `L` above `R.Ps.v`.
   Hence `Gal(L/E)` is solvable (`isSolvable_of_hasUniquePlaceAbove`), and
   `PrimeCyclicBaseChangeTower.nonempty_of_isSolvable` gives a prime cyclic
   tower `Tw` from `E` to `L`. The adele quotients of `L` and of all levels
   are compact (`compactSpace_adeleQuotient`). `L` is totally complex
   because the CM field `E` is (`isTotallyComplex_of_algebra`).
2. **Chain.** The weak induction gives `r + 1 = [E' : E]`. So
   `exists_isRightCosetFamily` gives right coset representatives
   `ρ : Fin (r + 1) → Gal(L/E)`. Then
   `PrimeCyclicBaseChangeTower.exists_isobaricChain_endsAtHeckeFamily` gives a
   chain `Dc` along `Tw`. Its inputs are
   `cuspidalArithmeticSpectralTransport` and `hBC`, the latter through
   `exists_weakBaseChange_step_of_isTotallyComplex`. The chain is unitary, a
   successive weak base change, and starts at the one-constituent datum of
   `S`. Its terminal datum has the Hecke family
   `WeakInduction.conjugateNormFamily R.ξ ρ`, whose `i`-th member is
   `ξ ∘ N_{L/E'} ∘ ρ i`.
3. **Coordinates.** Fix a complex place `v` of `E`. Let
   `ψ = ComplexEmbedding.lift L v.embedding`, which extends the selected
   embedding of `v`, and let `u = mk ψ`. For each place `w` of `E'` above
   `v`, choose a parameter `dξ w` of `ξ` at `w`
   (`ComplexPlaceHeckeTwist.exists_hasComplexPlaceParameter`). Let `Z i` be
   `dξ` of the `i`-th coset place, read in the `i`-th coset embedding
   (`readParameter`).
4. **Top.** At `u`, in the coordinate of `ψ`, the `i`-th conjugate character
   has the parameter `Z i`. Let `τ' = ψ ∘ (ρ i)⁻¹`, so that `τ' ∘ ι` is the
   coset embedding. Then `ξ` has at `mk (τ' ∘ ι)` the block `Z i` read in
   `τ' ∘ ι`. The norm rule `hasComplexPlaceParameter_comp_ideleClassNorm_read`
   moves this to `ξ ∘ N_{L/E'}` at `mk τ'`. The pullback rule
   `heckeCharacter_hasComplexPlaceParameter_comap_read` along `ρ i` moves it to
   `u`, since `τ' ∘ ρ i = ψ`. Thus the family has the list `Z` read in `ψ`.
   The endpoint `hEnd hEuler`, applied at `L`, gives the same list for the
   terminal datum.
5. **Descent.**
   `PrimeCyclicBaseChangeTower.IsobaricChain.hasComplexPlaceParameter_start`
   (module `Langlands.Automorphic.Unramified.ComplexPlaceTowerDescent`)
   applies `hB7` along the tower. It gives the list `Z` read in
   `ψ ∘ (E → L) = v.embedding` for the one-constituent datum of `S` at `v`.
   That reading changes nothing. `IsobaricData.hasComplexPlaceParameter_ofCuspidal`
   then gives a parameter `ds'` of `S` at `v` that is a permutation of `Z`.
6. **Induced list.** Take the enumeration of the places above `v` given by
   `cosetPlace_bijective`, and the parameters `dξ`. Every coset embedding
   restricts to `v.embedding` on `E`. So the transport rule
   `complexPlaceParameterTransport_readParameters` reads each singleton
   `[dξ w]` at `v` as `[Z i]`. The Langlands sum `complexPlaceLanglandsSum`
   is therefore the list `Z` (`List.flatten_ofFn_singleton`). This gives
   `R.IsInducedComplexPlaceParameter v ds'`.

Of the validity conditions, the proof uses only the normal closure and the
unique place of `L` above `R.Ps.v`. The parity `b` is not used.

## Sources

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998), `harris-1998-local-langlands`, SHA-256
  `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
  Proposition 4.8, printed pp. 202–203 (PDF pp. 26–27), compares Mackey
  constituents along a prime cyclic tower. The Remark on p. 202 discusses
  the infinity types of the constituents. This proof derives the complex
  parameters of a supplied child from base change along such a tower. It is
  not a step written in the paper.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
  Theory of the Trace Formula* (1989), `arthur-clozel-1989-base-change`,
  Chapter III. Theorem 4.2(c), printed pp. 202–203, is the source of the
  isobaric base change premise. Theorem 5.1, printed p. 212, is the source of
  the complex-place compatibility premise, as cited by their statement pages.
- J. Tate, *Number theoretic background*, Corvallis Part II (1979),
  `tate-1979-number-theoretic-background`, (2.3.5), printed p. 12. This
  restriction formula for induced representations underlies the Euler
  product of weak induction (module `Langlands.Automorphic.Unramified.WeakInduction`).
  `exists_isobaricChain_endsAtHeckeFamily` uses that Euler product.
