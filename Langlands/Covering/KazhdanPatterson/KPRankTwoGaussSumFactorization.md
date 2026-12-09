# Local factorization of the rank-two restricted Gauss sum

Let `hζ` be a primitive \(n\)-th root of unity in \(K\), and suppose every finite place outside \(S\)
is tame for \(n\) (lies in `kpNumberFieldTamePlaces n`). Let \(\varepsilon\colon\mu_n(K)\to\mathbf C^\times\)
be a homomorphism. Let \(\psi\) satisfy `IsKPRankTwoGaussAdditiveCharacter ψ S`: it is continuous,
trivial on the diagonal image of \(K\), and nontrivial, with conductor \(\mathcal O_v\) at every finite
\(v\notin S\). Let \(X\) and \(c\ne 0\) lie in the ring \(R=\mathcal O_{K,S}\) of \(S\)-integers, and let
\(T\) be a set of representatives satisfying `IsKPRestrictedGaussRepresentativeSet ψ S X c T`.
Under these hypotheses this module proves `kpRestrictedGaussSum_eq_prod_localGaussSum`: the
restricted Gauss sum
\(g(\varepsilon,X,c)\) of Kazhdan–Patterson §II.3 [1] (`kpRestrictedGaussSum`) is the product of
local Gauss sums, one for each finite place \(v\notin S\) dividing \(c\). This multiplicativity is
how the size of \(g\) is controlled. The module `KPRankTwoGaussSumBound` bounds the local
factors. Everything is in the namespace `Langlands.KazhdanPatterson.KPRankTwoGaussFactor`.

## Approximation

`exists_integer_approx` approximates integral local targets at finitely many places by an
algebraic integer, to given levels at most \(0\). It is an application of strong approximation
`Hecke.exists_approx`. `exists_sInteger_approx` is the same statement for \(S\)-integer targets
at places outside \(S\).

## Local ideals

`divisorPlaces S c` is the finite set of places \(v\notin S\) with \(v(c)<1\)
(`mem_divisorPlaces`). For \(v\notin S\), `localIdeal c v` is the ideal of \(x\in R\) with
\(v(x)\le v(c)\). `localOrder c v` is the order \(k_v\) of \(c\) at \(v\), and `divisorIdeal` is
`localIdeal` restricted to the places of `divisorPlaces S c`.

- `iInf_divisorIdeal`: the intersection of the divisor ideals is \(cR\). If \(v(x)\le v(c)\) for
  every \(v\) in the divisor, then \(x/c\) is integral at every place outside \(S\).
- `isCoprime_divisorIdeal`: the divisor ideals at distinct places are pairwise coprime. By
  `exists_sInteger_approx` there is an element close to \(0\) at one place and to \(1\) at the other.
- `card_localQuotient_le`: \(\#(R/I_v)\le q_v^{k_v}\), where \(q_v\) is the absolute norm of \(v\).
  `exists_integer_sub_mem` shows that \(\mathcal O_K\to R/I_v\) is surjective, and
  `pow_le_comap_localIdeal` shows that its kernel contains \(\mathfrak p_v^{k_v}\). So
  \(R/I_v\) is a quotient of \(\mathcal O_K/\mathfrak p_v^{k_v}\) (`integerQuotientMap`,
  `integerQuotientMap_surjective`), and that ring has \(q_v^{k_v}\) elements.

## Local factors of a summand

`gaussSummand` is the summand of the restricted Gauss sum at \(d\). It is
\(\varepsilon\bigl(\bigl(\tfrac{d}{c}\bigr)_{\!S}\bigr)\) (one when \(d=0\)) times the archimedean
additive phase \(\prod_{w\mid\infty}\psi_w(Xd/c)\) (`kpRestrictedGaussSum_eq_sum`).

- `localSymbol` is \(\varepsilon((c,d)_v)\) for the local symbol \(P\) at \(v\). Unfolding the
  definition of the restricted Legendre symbol identifies it with the product of the local
  symbols over `divisorPlaces S c`.
- `localPhase` is \(\psi_v(-Xd/c)\). `archimedeanPhase_eq_prod` writes the archimedean phase as the
  product of the local phases over `divisorPlaces S c`. It applies `diagonal_additive_product` to
  \(x=Xd/c\). The local characters at \(S\) are trivial at \(x\) by the representative bound. At the
  finite places outside \(S\) and outside the divisor they are trivial because \(x\) is integral
  there (`valuation_mul_div_le_one_of_not_mem`, `additive_eq_one_of_valuation_le_one`). The
  argument is that of `gaussArchimedeanPhase_eq` in `KPRankTwoGaussSumWellDefinedProof`.
- `gaussSummand_eq_prod`: the summand at a representative is the product over the divisor of the
  local terms `localTerm` \(=\) `localSymbol` \(\cdot\) `localPhase`.

The local term at \(v\) depends only on the class of \(d\) modulo \(I_v\) when \(d\) is a \(v\)-adic
unit (`localTerm_eq_of_sub_mem`). For the phase, \(X(d-e)/c\) is \(v\)-integral and the additive
character has conductor \(\mathcal O_v\) (`localPhase_eq_of_sub_mem`). For the symbol, \(d/e\) is
a principal unit at \(v\), and the tame local symbol is trivial on principal units
(`placePairing_principalUnit_right`, `localSymbol_eq_of_sub_mem`); this follows the argument of
the lemma of the same name in `KPRankTwoGaussSumWellDefinedProof`.

## Chinese remainder theorem

`localGaussSum c v` is the sum of the local term at \(v\) over the units of \(R/I_v\), each
evaluated at a chosen lift (`residueLift`). The proof of
`kpRestrictedGaussSum_eq_prod_localGaussSum` expands the product of the local sums as a sum over
tuples of local units (`Finset.prod_univ_sum`). It then matches tuples with the representatives
by `Finset.sum_nbij`, sending \(d\in T\) to its residues. The representative condition says that
\(T\) maps bijectively onto the units of \(R/cR\). The map is injective because
\(cR=\bigcap_v I_v\). It is surjective onto tuples of units because
\(R/cR\cong\prod_v R/I_v\) by `Ideal.quotientInfRingEquivPiQuotient`. Matched summands agree by `gaussSummand_eq_prod` and
`localTerm_eq_of_sub_mem`.

## Reference

[1] D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de
l'IHÉS 59 (1984), §II.3, pp. 129–132.
