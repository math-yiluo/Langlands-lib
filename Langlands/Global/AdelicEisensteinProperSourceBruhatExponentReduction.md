# Nonunitary exponents of the proper-source Bruhat summands

## Statement

`EisensteinProperSourceBruhatExponentReductionStatement` is the implication

* `AutomorphicExponentDecompositionStatement.{0}` (finite decomposition of an automorphic
  function on `U_J(𝔸) M_J(F) \ G(𝔸)` into components with polynomial orbits under the
  positive split component), and
* `SquareIntegrableConstantTermExponentSignsStatement` (for a square-integrable inducing form
  `φ` on `P_I` and `P_{I₁} ⊊ P_I`, every nonzero component of a normalized exponent
  decomposition of `φ_{P_{I₁}}` has strictly negative coefficients on the simple roots of
  `M_I` omitted by `M_{I₁}`, after restriction to the split component of `P_{I₁}`)

imply `EisensteinProperSourceBruhatExponentStatement`. The conclusion is the expansion
`HasNonunitaryAffineExponentExpansion J` of the sum of the Bruhat summands
`b.summand hKmin w φ λ` over the minimal Weyl elements `w` with source index
`P_w = b.sourceIndex w ≠ P_I`, on the `R`-regular parameters for some radius `R`. This is
the content of Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein
series* (2011), (13) and Lemma 6, printed pp. 321–323: the summands with proper source
intersection have exponents `[w(λ + μ)]_J`, and for them `Re [wμ]_J ≠ 0`.

## Helper results

* `StandardParabolicFamily.parameterRealPart_eq_zero_of_splitRestrict`: a parameter `y` of
  `P_J` has zero real part if the real part of its restriction to the split component
  `A_J` vanishes (`realParameterRestriction_splitComponent_injective`).
* `StandardParabolicFamily.parameterRealPart_splitRestrict_of_negativeCoefficients`: for a
  parameter `mu` of `P_{I₁}`, a finite family `d` indexed by the simple roots `α` of `M_I`
  omitted by `M_{I₁}`, and the identity of `HasNegativeRelativeExponentCoefficients`
  read through the maximal split torus (equality after `chamberEmbedding` and restriction
  along `f_{I₁}`), the real part of `mu` on `A_{I₁}` equals `∑ d α ⊗ (α ∘ f_{I₁})`. The proof
  identifies the restriction to `A_{I₁}` with restriction through the torus factor
  `f_{I₁}` followed by the Levi torus.
* `StandardBruhatPiece.parameterRealPart_weylNested_sum`: for a Bruhat piece from
  `(P_{I₁}, P_{J₁})` inside `(P_I, P_J)` with Weyl representative `n`, `J₁ ≤ J`, a retraction
  `π` of the Levi of `P_{J₁}`, a parameter `mu` of `P_{I₁}` and a finite family of characters
  `α r` of the maximal split torus with real weights `c r` such that the real part of `mu` on
  `A_{I₁}` is `∑ c r ⊗ (α r ∘ f_{I₁})`, the real part on `A_J` of the nested restriction of the
  Weyl transport `weylParameter (fam.l I₁) pc.conjugation π mu` is
  `∑ c r ⊗ (w(α r) ∘ f_J)`, where `w` is the class of `n`. The proof factors
  `A_J → A_{J₁} → M_{J₁} → M_{I₁}` through `A_{I₁}` by a map `k` that is compatible with the
  torus factors and with conjugation by `n`.
* `StandardBruhatConstantTermData.parameterRealPart_bruhatOffset_ne_zero` (Lapid, Lemma 6):
  let `w` be a minimal Weyl element with `b.sourceIndex w ≠ I`, `π` a retraction of the Levi
  of `P_{b.targetIndex w}`, `mu` a parameter of `P_w`, and `d α < 0` for every simple root `α`
  of `M_I` omitted by `M_w`, with the real part of `mu` on `A_w` equal to
  `∑ d α ⊗ (α ∘ f_w)`. Then the parameter of `P_J` obtained from `mu` by Weyl transport along
  the Bruhat piece of `w` and nested restriction has nonzero real part. If it vanished, the
  previous lemma would give `0 = ∑ d α ⊗ (wα ∘ f_J)` on `A_J`. Pair this with `1 ⊗ ξ`, where
  `ξ` is an integral lift to `A_J` of the standard cocharacter `ζ` of `P_J`
  (`exists_standardCocharacter_lift`). Then `latticePairing_restrict_cocharacterMapInt` gives
  `∑ d α ⟨wα, ζ⟩ = 0`. By `bruhatStrictRootCoefficient` with the functional `⟨·, ζ⟩`, this sum
  is `∑ c β ⟨β, ζ⟩`, with all `c β ≤ 0` and `c β₀ < 0` for some simple root `β₀ ∉ J`. Since
  `⟨β, ζ⟩ = 0` for `β ∈ J` and `⟨β, ζ⟩ > 0` for simple `β ∉ J`, the sum is negative, a
  contradiction.

## Proof of `eisensteinProperSourceBruhatExponentReduction`

1. `standardBruhatConstantTerm` gives a radius `R` such that, at every `R`-regular `λ`, the
   intertwining integrals of every Bruhat summand are integrable and their coset series are
   summable.
2. For each minimal Weyl element `w`, the constant term `φ_{P_w}` is automorphic
   (`constantTermAutomorphy`). `AutomorphicExponentDecompositionStatement.{0}` decomposes it
   into finitely many components with polynomial orbits, and the zero components are
   discarded. One degree bound per `w` is the supremum over the remaining exponents. If
   `P_w ≠ P_I`, shifting the exponents by the half modulus `ρ_{P_w}` (`hasExponent_iff`)
   gives a normalized decomposition. Then `SquareIntegrableConstantTermExponentSignsStatement`
   shows that every remaining exponent `ν` has `ν - ρ_{P_w}` with strictly negative omitted
   coefficients.
3. The labels are indexed by the pairs `(w, ν)` with `P_w ≠ P_I` and `ν` a remaining
   exponent of `φ_{P_w}`, enumerated by `Fintype.equivFin`. A retraction `π_w` of the Levi of
   `P_{b.targetIndex w}` comes from `exists_unipotentRadical_retraction`. The linear part is
   `exponentSlope` of the piece of `w`. The offset is the nested restriction to `P_J` of the
   Weyl transport of `ν - ρ_{P_w}`, so that `exponentOffset` is the offset plus `ρ_J`. The
   degree is the bound of `w`.
4. Each linear part sends imaginary parameters to parameters with zero real part, by
   `exponentSlope_pullback`, `parameterRealPart_restrict_slope_imaginary` and
   `parameterRealPart_eq_zero_of_splitRestrict`.
5. Each offset has nonzero real part. The proof combines the coefficients of step 2,
   `parameterRealPart_splitRestrict_of_negativeCoefficients` and
   `parameterRealPart_bruhatOffset_ne_zero`.
6. At an `R`-regular `λ`, `pieceSeries_exponentExpansion` writes each proper-source summand
   as a sum over its exponents `ν` of functions with polynomial orbit of degree at most the
   bound of `w` and raw label `exponentSlope λ + exponentOffset ν`, which is
   `L λ + c + ρ_J`. Summing over the proper-source `w` (`Finset.sum_subtype`) and regrouping
   over the pairs (`Fintype.sum_sigma`, `Equiv.sum_comp`) gives the required expansion.

The route of step 5 differs from Lapid's proof of Lemma 6. The strict negativity on the
source side is the premise `SquareIntegrableConstantTermExponentSignsStatement`
(Mœglin–Waldspurger I.4.11 in Lapid). The transport to the target uses the root
coefficients of `bruhatStrictRootCoefficient` and the standard cocharacter of `P_J`, not
the fundamental coweights.
