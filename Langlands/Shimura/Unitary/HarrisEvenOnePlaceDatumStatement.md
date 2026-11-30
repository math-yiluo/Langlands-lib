# The one-place division datum over an even-degree totally real field

The module `Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatumStatement` defines three
propositions in the namespace `Langlands.Shimura.FiniteUnitary`. It states them and
proves none of them.

## The datum for the CM composite

`HarrisEvenOnePlaceDatumStatement` has the hypotheses of the geometric endpoint
`Langlands.GaloisRepresentation.HarrisEvenGeometricMultiplicityStatement` on the fields
and the place: a CM field `E : Type`, intermediate fields `E₀` and `K₀` of `E/ℚ` with
`E₀` totally real (an instance argument) and of even degree over `ℚ`, `K₀` totally
complex of degree two, `E₀ ⊔ K₀ = ⊤`, a rank `n = r + 1` with `r ≥ 1`, and a finite
place `v` of `E` whose rational residue characteristic `p` splits in `K₀`
(`Harris.IsSplitImaginaryQuadratic`). Put `v₀ = v.under (𝓞 E₀)`, the place of `E₀`
below `v`. The conclusion supplies:

- the structures `IsQuadraticExtension E₀ E`, `IsCMField K₀` and
  `IsQuadraticExtension ℚ K₀` (they follow from the hypotheses);
- a carrier `A : Type` with a ring structure, an `E`-algebra structure and a
  `ℚ`-algebra structure, with the scalar towers `ℚ → E₀ → A` and `ℚ → E → A`, and `A`
  finite over `ℚ`. The `E₀`-algebra structure on `A` is the restriction of the
  `E`-algebra structure (the Mathlib instance for an intermediate field);
- `D : CentralSimpleUnitaryData E₀ E A (r + 1)`, a central simple `E`-algebra of rank
  `n` with an involution of the second kind over `E₀`;
- a complex embedding `e : E →+* ℂ` and Harris's signature charts `C` for `D` with
  the CM-type section `harrisCMSection E₀ (algebraMap K₀ E) (e ∘ (K₀ → E))`, the
  section that extends each real place of `E₀` to `E` by the embedding of `K₀` cut out
  by `e`;

such that

1. `D` is a division algebra (`D.IsDivision`);
2. the distinguished real place of `C` is the place of `E₀` below `e`, the
   distinguished complex embedding of `C` is `e`, and the reflex field of `D` with the
   charts `C` (`D.realReflexField C`) is `e(E)`;
3. `E₀` has a real place different from the distinguished one;
4. `v₀` is split in `E` (`IsSplitPlace`, an identification of the completed centre with
   `E₀,v₀ × E₀,v₀` carrying conjugation to the swap); the completed algebra is a
   division algebra at every place of `E` above `v₀` (`IsDivisionAbove`); and `D` is
   the maximal-Witt (quasi-split) model at every other finite place of `E₀`
   (`IsQuasiSplitAt`);
5. `v` lies above `v₀`, `v ≠ v̄` for the complex conjugate `v̄ = Harris.conjPlace E v`,
   and every place of `E` above `v₀` is `v` or `v̄`;
6. writing `E_w ⊗_E A` for the completed algebra at a finite place `w` of `E`, the
   algebra `E_w ⊗_E A` is a division algebra for `w = v` and for `w = v̄`
   (`IsDivisionAt`), and it is isomorphic to the matrix algebra `M_n(E_w)` at every
   other finite place `w` of `E` (`IsSplitAt`).

Clauses 1, 2, 4 are the data on which `RightFrame.ClozelSimilitudeTransferStatement` and
`RightFrame.ClozelMiddleDegreeOccurrenceStatement` (module
`Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement`) are stated,
with their totally real field `↥E₀`, CM field `E` and imaginary quadratic field `↥K₀`;
clause 3 gives their rank condition `3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished` in every rank
`n ≥ 2`, rank two included. Clauses 5 and 6 are the local hypotheses of the global
Jacquet–Langlands statements of the module
`Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLStatement` at the pair of
places `v, v̄`.

## Two local statements on a general datum

- `SplitPlaceConjugatePairStatement`: for a CM field `K` quadratic over a totally real
  field `E` and a finite place `v₀` of `E` split in `K`, every place `w` of `K` above
  `v₀` differs from its complex conjugate, the conjugate lies above `v₀`, and every place
  of `K` above `v₀` is `w` or its conjugate. The complex conjugation of `K` is the
  nontrivial automorphism of `K/E`, since a totally real subfield of index two in a CM
  field is its maximal totally real subfield; the Galois group of `K/E` permutes the
  places above `v₀` transitively, and a split place has exactly two.
- `QuasiSplitIsSplitAtStatement`: if `D` is the maximal-Witt model at a finite place
  `v` of `E`, an isomorphism `E_v ⊗_E A ≅ M_n(K ⊗_E E_v)` compatible with the centre,
  then `K_w ⊗_K A ≅ M_n(K_w)` at every place `w` of `K` above `v`: the completed centre
  `K ⊗_E E_v` is the product of the completions `K_w`, and the centre-compatible
  isomorphism restricts to each factor.

## Sources and how the statement is obtained

- Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), Proposition 2.3 and the remark that
  the split place may be chosen, printed p. 105, proof pp. 105–106. This is the source
  of the profile stated here: a division algebra with involution of the second kind,
  of signature `(n − 1, 1)` at one real place and definite at the others, divided at
  the two places above one prescribed split finite place and quasi-split at every
  other finite place.
- Harris, *Supercuspidal representations in the cohomology of Drinfel'd upper half
  spaces; elaboration of Carayol's program*, Invent. Math. 129 (1997). In Harris's
  notation the totally real field is `E` and the CM field is `K`; here they are `E₀`
  and `E`. Section 1, printed pp. 79–80, chooses the place `v` of the totally real
  field above `p`, the CM quadratic extension in which the primes above `p` split, the
  two places `v₁, v₂` above `v`, and a division algebra of rank `n` over the CM field
  with invariants `1/n` and `−1/n` at `v₁` and `v₂` and an involution of the second
  kind whose unitary group is `U(n − 1, 1)` at one real place and compact at the
  others. Section 2, printed pp. 88–89, takes the CM field to be the composite of the
  totally real field with an imaginary quadratic field `K₀` in which `p` splits,
  chooses the CM type of the embeddings inducing one of the two primes of `K₀` above
  `p`, and identifies the reflex field with the image of the CM field under the
  embedding above the distinguished real place. Printed p. 100 recalls this CM type
  and reflex field.

Harris's local assumptions are stronger than the ones stated here: his algebra is a
division algebra at a large number of further finite places, so that his unitary groups
stay in the class treated by Kottwitz and Clozel, and from §2 on at every place above
`p`. The datum here keeps Clozel's one-place profile, with a single pair of division
places, which is the profile the Library's transfer and occurrence statements use.

The datum combines results stated in the Library:

- `ClozelOnePlaceExistenceStatement` (module
  `Langlands.Shimura.Unitary.ClozelOnePlaceExistenceStatement`), proved by
  `clozelOnePlaceExistence`, at `n = r + 1 ≥ 2` and the place `v₀`; the degree of `E₀`
  is even, so its parity condition holds in every rank. It gives clauses 1 and 4 and
  Harris's signature;
- `HarrisReflexAtEmbeddingStatement`, proved by `harrisReflexAtEmbedding`, at an
  embedding `e` above the distinguished real place of that signature; it gives clause 2;
- `HarrisCMCompositeSplitCenterStatement`, proved by `harrisCMCompositeSplitCenter`,
  which gives the split centre at `v₀`, the inequality `v ≠ v̄` and the two places
  of clause 5;
- an even degree is positive, so a totally real `E₀` of even degree has at least two
  real places (clause 3);
- clause 6 follows from clause 4, clause 5 and `QuasiSplitIsSplitAtStatement`.

The algebra of Clozel's statement carries its own `E₀`-algebra structure with a scalar
tower; the datum here uses the restriction of the `E`-algebra structure, which agrees
with it through the tower.
