# Aubert duals of products of unitary Speh representations

This module computes the support-adjusted Aubert dual of an irreducible
product of unitary Speh representations of `GL_N` over a p-adic field. Write
`a(n, d)^ρ` for Tadić's multisegment `tadicMultisegment ρ n d hd`: `n`
segments of length `d` built on the cuspidal datum `ρ`, centered at
`j - (n - 1)/2` for `j = 0, …, n - 1`. Let `ρ_1, …, ρ_r` be unitary cuspidal
data (`CuspidalDatum.IsUnitary`) and `A_i, B_i` positive integers. Let `π` be a
Langlands head of `∑ a(B_i, A_i)^(ρ_i)` and `π̂` a Langlands head of the
transposed sum `∑ a(A_i, B_i)^(ρ_i)`, both on `GL_N` with `N > 0`. Then

- `adjustedOperator_tadicSum`: `Aubert.adjustedOperator F T N [π] = [π̂]`;
- `alternatingOperator_tadicSum`: `Aubert.alternatingOperator F T N [π]` is
  `[π̂]` or `-[π̂]`.

Here `[·]` is `GeneralLinear.finiteLengthClass` in the exact finite-length
Grothendieck group, and the finite-length proofs are arbitrary. The
representations are `SmoothRep.{0, uF, max uF uV}` and the multisegments
`T.Multisegment.{max uF uV, uF}`, the universes of the Library's
Moeglin–Waldspurger and Langlands-head statements.

Mathematically, `π` is the irreducible unitary product `×_i u(δ_i, A_i)` of
Speh representations (Bernstein's irreducibility of unitary products), the
Aubert involution is multiplicative (Aubert 1995, Théorème 1.7(2)) and sends a
Speh representation to the transposed one (Moeglin–Waldspurger 1986, through
the rectangle computation of their algorithm). The proof below uses exactly
these three facts, in the form in which the Library states and proves them.

## The exchange relation

`UnitaryExchange F T n a b` says that there are representations `π` and `πD`
of `GL_n` such that `π` is a Langlands head of `a`, `πD` is a Langlands head
of `b`, both are unitarizable, and the adjusted Aubert operator sends the
class of `π` to the class of `πD`. It is an internal predicate of this module,
used to carry unitarity through the induction on the number of pieces.

- `UnitaryExchange.tadic`: for unitary `ρ` and positive `n, d`, the relation
  holds between `a(n, d)^ρ` and `a(d, n)^ρ` on `GL_N`, `N` the degree of
  `a(n, d)^ρ`. The proof takes the integer rectangle
  `MoeglinWaldspurger.rectangle 0 (n-1) (d-1)` at the centering offset
  `x = -(n + d - 2)/2`. By `SpehNeighborProduct.realize_rectangle_tadic` and
  `realize_dual_rectangle_tadic` it realizes to `a(n, d)^ρ`, and its MW dual
  realizes to `a(d, n)^ρ`. The degrees agree by
  `MoeglinWaldspurger.realize_degree_eq_of_support_eq` and
  `supportPreservation`. Heads exist by
  `SpehNeighborProduct.exists_isLanglandsHead`. The adjusted operator sends one
  head to the other by `MoeglinWaldspurger.universalAubertCorrectness`,
  instantiated at the cuspidal-carrier universe `max uF uV`. Both heads are
  Speh representations (`exists_isSpeh_of_isLanglandsHead`, which uses that
  `ρ` is unitary), hence unitarizable (`isUnitarizable_of_isSpeh` with
  `spehUnitarizability`).
- `binaryProduct_head`: for positive `m, m'`, if `π` and `π'` on `GL_m` and
  `GL_m'` are unitarizable Langlands heads of `a` and `a'`, their normalized
  product `T.binaryNormalizedProductFunctor m m'` is a unitarizable Langlands
  head of `a + a'`. For positive ranks this functor is the normalized
  induction on the binary block shape (`binaryNormalizedProductFunctor_of_pos`).
  The product is irreducible and unitarizable by
  `bernsteinUnitaryProductIrreducibility`, and then a Langlands head of
  `∑ i : Fin 2` of the labels by `irreducibleLanglandsHeadProduct`.
- `UnitaryExchange.add`: the relation for `(m, a, b)` and `(m', a', b')`, with
  `m, m' > 0`, gives it for `(m + m', a + a', b + b')`. The heads are the two
  binary products of `binaryProduct_head`. For the classes, the proof works in
  the graded Grothendieck ring `Aubert.gradedInductionRing`, built from
  `Aubert.binaryProductExactness` and `Aubert.gradedInductionRingLaws`. The
  class of a binary product is the product of the classes
  (`LanglandsHeadDuality.gradedInclusion_mul_gradedInclusion`). The graded
  adjusted operator is multiplicative
  (`LanglandsHeadDuality.gradedAdjustedOperator_mul`) and restricts to the
  adjusted operator in each degree (`Aubert.gradedAdjustedOperator_homogeneous`).
  The homogeneous inclusion is injective (`gradedInclusion_injective`, from
  `DirectSum.of_injective`).
- `UnitaryExchange.sum`: over a nonempty finite set of pieces of positive
  rank, the relation for each piece gives it for the sums, by
  `Finset.Nonempty.cons_induction` and `UnitaryExchange.add`.
- `UnitaryExchange.tadicSum`: the relation between `∑_{i ∈ s} a(n_i, d_i)^(ρ_i)`
  and `∑_{i ∈ s} a(d_i, n_i)^(ρ_i)` for nonempty `s` and unitary `ρ_i`, on
  `GL_N` with `N` the degree of the first sum. It combines
  `UnitaryExchange.tadic`, `UnitaryExchange.sum`, the positivity of the degree
  of each piece (`tadicMultisegment_degree_pos`, from `tadicMultisegment_degree`
  and `CuspidalDatum.rank_pos`) and additivity of the degree
  (`multisegment_degree_sum`). `UnitaryExchange.of_rank_eq` transports the
  rank along an equality.

## From the relation to arbitrary heads

- `UnitaryExchange.adjustedOperator_eq`: if the relation holds between `a` and
  `b` on `GL_N`, then for any Langlands heads `π` of `a` and `πD` of `b` the
  adjusted operator sends `[π]` to `[πD]`. Langlands heads of the same
  multisegment are isomorphic (`multisegmentHeadClassification`), and
  isomorphic representations have the same class
  (`FiniteLengthGrothendieckGroup.ofObject_eq_of_iso`).
- `UnitaryExchange.alternatingOperator_eq`: in the same situation the
  alternating operator sends `[π]` to `[πD]` or `-[πD]`. On an irreducible
  representation the adjusted operator is the alternating one multiplied by
  `Aubert.supportSign` (`Aubert.adjustedOperator_irreducible`), and this sign
  is `1` or `-1` (`Aubert.supportSign_eq_one_or_neg_one`).
- `degree_eq_of_isLanglandsHead`: a multisegment with a Langlands head on
  `GL_N` has degree `N`.
- `adjustedOperator_tadicSum` and `alternatingOperator_tadicSum` are the two
  results stated at the top, for families indexed by `Fin r`. The hypothesis
  `N > 0` with `degree_eq_of_isLanglandsHead` excludes `r = 0`, so
  `UnitaryExchange.tadicSum` applies to `Finset.univ` with `n_i = B_i`,
  `d_i = A_i`.

## Sources

- A.-M. Aubert, *Dualité dans le groupe de Grothendieck des représentations
  lisses de longueur finie*, Trans. Amer. Math. Soc. 347 (1995),
  pp. 2179–2189, Théorème 1.7(2) (compatibility with parabolic induction), in
  the Library as the graded multiplicativity used above.
- C. Mœglin and J.-L. Waldspurger, *Sur l'involution de Zelevinski*, J. reine
  angew. Math. 372 (1986), through the Library's
  `MoeglinWaldspurger.UniversalAubertCorrectness`.
- J. Bernstein, *P-invariant distributions on GL(N) and the classification of
  unitary representations of GL(N) (non-Archimedean case)* (1984), for the
  irreducibility of unitary products, through
  `BernsteinUnitaryProductIrreducibility`.
- M. Tadić, *Classification of unitary representations in irreducible
  representations of general linear group (non-Archimedean case)*, Ann. Sci.
  ÉNS 19 (1986), for the multisegments `a(n, d)^ρ` and the unitarity of Speh
  representations.
