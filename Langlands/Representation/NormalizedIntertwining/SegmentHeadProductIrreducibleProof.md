# Irreducibility of products of twisted Speh heads (MW §I.9)

Module `Langlands.Representation.NormalizedIntertwining.SegmentHeadProductIrreducibleProof`.

The theorem `Langlands.NormalizedIntertwining.segmentHeadProductIrreducible` proves the
published proposition
`Langlands.NormalizedIntertwining.SegmentHeadProductIrreducibleStatement.{uF, uV}` (module
`Langlands.Representation.NormalizedIntertwining.GenericSegmentInputs`). It needs no
hypotheses and holds for independent universes `uF` and `uV`.

## Statement

The statement is the Proposition of §I.9 of Mœglin–Waldspurger, *Le spectre résiduel de
GL(n)*, Ann. Sci. ÉNS 22 (1989) (printed p. 638), for the triples `(δ_l, v_l + a, v_l + b)`
of its application in §I.11 (printed p. 642). Fix a prime `p`, `F : PadicField p` with its
canonical topological data, and a block shape `C` of `n` with block sizes `N_l`. Let `δ_l`
be irreducible, unitarizable, square-integrable representations of `GL_{N_l}(F)`, let
`|v_l| < 1/2`, `a ∈ ℝ`, `k ∈ ℕ` and `b = a + k`, and let `J_l` be an irreducible head
(`Classification.IsIrreducibleHead`) of
`δ_l[v_l + a + k] × ⋯ × δ_l[v_l + a]`, that is, of
`twistedProductInduced (BlockShape.uniform (k + 1) N_l _) (fun _ => δ_l)
(fun j => v_l + a + k - j)`. Then the normalized product `J_1 × ⋯ × J_q`, over the shape
`scaledShape C (k + 1)`, is irreducible.

Below, `ν^s` is the twist `segmentFactor · s` by the `s`-th power of the absolute value of
the determinant, and `c = a + k/2`.

## Proof

The Lean proof does not use intertwining operators. It deduces the irreducibility from
the unitary theory: Tadić's irreducibility and unitarity of complementary series of Speh
representations, Bernstein's irreducibility of unitary products, and a cancellation
argument in the Grothendieck ring.

1. **The heads are twisted Speh representations.** `isSpeh_of_isIrreducibleHead` shows
   that `u_l = ν^(-v_l) ν^(-c) J_l` satisfies `IsSpeh` for the discrete-series datum
   `headDatum = (δ_l, k + 1)`. Twisting an irreducible head of a twisted product by `ν^s`
   gives an irreducible head of the product with all exponents shifted by `s`
   (`isIrreducibleHead_translate`, module `GenericSegmentImageHead`). After the two
   twists the exponents are `-v + (-(a + k/2) + (v + a + k - i)) = k/2 - i`, which are the
   exponents `SpehDatum.exponent` of the centered product defining `u(δ_l, k + 1)`. The
   uniqueness clause of `IsSpeh` comes from
   `Classification.IsIrreducibleHead.nonempty_equiv_of_quotient`: every irreducible
   quotient of the product is equivalent to the head.

2. **Complementary series.** `complementaryProduct_irreducible_unitarizable` shows that
   for a Speh representation `u` of a discrete-series datum and `|α| < 1/2` the product
   `ν^α u × ν^(-α) u` (`Classification.complementaryProduct`) is irreducible and
   unitarizable. The representation `u` is unitarizable by
   `Classification.spehUnitarizability` (Tadić 1986, Theorem A.8). For `α ≠ 0`,
   irreducibility is `Classification.spehComplementaryIrreducibility`. For `α = 0` the
   product is `u × u`, after replacing `ν^0 u` by `u` (`segmentFactorZeroIso`), and
   Bernstein's theorem `Classification.bernsteinUnitaryProductIrreducibility` applies.
   Unitarizability then follows from `Classification.complementarySeriesUnitarity`
   (Tadić 1986, Proposition 2.9) with the bound `α₀ = 1/2`.

3. **Bernstein.** By step 2 at `α = v_l`, the representations
   `π_l = ν^(v_l) u_l × ν^(-v_l) u_l` are irreducible and unitarizable. Hence
   `Π = π_1 × ⋯ × π_q` is irreducible by `bernsteinUnitaryProductIrreducibility`.

4. **Classes.** The graded Grothendieck group carries the ring structure
   `TadicBlockRing.ringR`, and `TadicBlockRing.cls` is the class of a finite-length
   representation. Products have product classes (`cls_product`), and isomorphic
   representations have equal classes (`cls_eq_of_iso`). Set
   `P' = ν^(-c) J_1 × ⋯ × ν^(-c) J_q` and `Q = ν^(-v_1) u_1 × ⋯ × ν^(-v_q) u_q`. Since
   `ν^(-c) J_l ≅ ν^(v_l) u_l` (`segmentFactorCancelIso`), the class of `P'` is
   `∏ cls(ν^(v_l) u_l)`. By `cls_tadicComplementaryProduct`, the class of `π_l` is
   `cls(ν^(v_l) u_l) · cls(ν^(-v_l) u_l)`. Therefore `cls P' · cls Q = cls Π`.

5. **An effective factor of an irreducible class.** `isIrreducible_of_cls_mul_eq` shows that if
   `cls P · cls Q` is the class of an irreducible representation, then `P` is
   irreducible. The class of an irreducible representation is a basis class. The ring
   is a domain (`TadicBlockRing.isDomain_R`). `totalCount` counts irreducible
   constituents with multiplicity, and a nonzero effective class has
   `totalCount ≥ 1` (`one_le_totalCount`, from `coeff_mul_le_weightedCount`). In
   `eq_basisClass_of_mul_eq`, let `x` and `y` be effective with `x · y` a basis class
   `e`, and let `b` be a basis class occurring in `x`. If `x ≠ b`, then
   `e = b · y + (x - b) · y` is a sum of two nonzero effective classes, so its total
   count is at least `2`. This contradicts `totalCount e = 1`. Hence `x = b`. For
   `x = cls P` the degree of `b` is the rank of `P`. Then `P` has the class of an
   irreducible representation, so it is irreducible
   (`SmoothRep.isIrreducible_of_class_eq_irreducible`).

6. **Untwisting.** Steps 3–5 give that `P'` is irreducible. By
   `twistedProductTranslationEquiv`, `P'` is equivalent to `ν^(-c)` applied to the product
   of the `ν^0 J_l`. Twisting preserves and reflects irreducibility
   (`SmoothRep.isIrreducible_twist_iff`). Blockwise, the isomorphisms `ν^0 J_l ≅ J_l`
   (`segmentFactorZeroIso`) identify that product with `J_1 × ⋯ × J_q`.

The main theorem sets `maxHeartbeats` to `1600000`: elaborating the whole proof exceeds
the default budget, although no single step is expensive.

## Auxiliary declarations

Namespace `Langlands.NormalizedIntertwining.SegmentHeadProduct`:

- `totalCount`: the weighted count with all weights `1`.
- `exists_coeff_ne_zero`: a nonzero class has a nonzero coefficient.
- `one_le_totalCount`: a nonzero effective class has total count at least `1`.
- `basisClass_ne_zero`: basis classes are nonzero.
- `eq_basisClass_of_mul_eq`: if two effective classes multiply to a basis class, the first is a
  basis class.
- `isIrreducible_of_cls_mul_eq`: the factor lemma of step 5.
- `headDatum`: the Speh datum `(δ, k + 1)`.
- `isSpeh_of_isIrreducibleHead`: step 1.
- `complementaryProduct_irreducible_unitarizable`: step 2.

## References

- C. Mœglin, J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
  605–674, §I.9 and §I.11.
- M. Tadić, *Classification of unitary representations in irreducible representations of
  general linear group (non-Archimedean case)*, Ann. Sci. ÉNS 19 (1986), 335–382:
  Proposition 2.9, Theorem A.8, and Bernstein's theorem as stated there (Theorem 2.5).
