# Proof of the open and canonical integral splittings of the Kazhdan–Patterson cover

The theorem `kpLocalIntegralSplitting` proves `KPLocalIntegralSplittingStatement`
(Kazhdan–Patterson, Propositions 0.1.2 and 0.1.3 with Remark 2).

**Scope.** \(F\) is a nonarchimedean local field containing a primitive \(n\)-th root of unity,
\(n\geq1\) and \(n\neq0\) in \(F\); the rank \(r\) is positive and \(c\in\mathbb Z\) is arbitrary.
\(H\) is the arithmetic Hilbert symbol or its inverse, the kernel of the type A Steinberg
projection of rank \(r+1\) is central, and \(\psi\) maps it to \(\mu_n(F)\) sending every torus
defect at \((a,b)\) to \(H^{-1}(a,b)\). The cocycle is \(\sigma=\) `steinbergKPCocycle hc ψ n hn hA H c`.
Write \(\mathcal O\) for the valuation ring and \(\mathfrak p\) for its maximal ideal.

**First assertion.** It is `exists_integral_localSplitData` (module `KPOpenIntegralSplitting`),
valid for every \(n\neq0\) in \(F\), including residue characteristic dividing \(n\).

**Tame arithmetic.** Assume \(|n|_F=1\). Then \(n\) is invertible in the residue field
(`tame_of_residueNormalizedAbsoluteValue_eq_one`, through the Library's identification of the
units of norm one with \(\mathcal O^\times\)). Two consequences are used.

- `pairing_eq_one_of_mem_units`: \(H(a,b)=1\) for units \(a,b\) of \(\mathcal O\). Units have
  order zero (`mem_orderHom_ker_of_mem_units`), and the Library's tame formula gives
  `LocalTorusCover.hilbertNormResidue_eq_one_of_mem_ker`.
- `mem_powers_of_principalLevel_one`: every unit \(u\equiv1\pmod{\mathfrak p}\) is an \(n\)-th power,
  by Hensel's lemma (`GaloisCohomology.Local.exists_pow_eq_of_mem_unitFiltration_one`).

`inv_pairing_skew` records \(H^{-1}(x,y)H^{-1}(y,x)=1\), from `hilbertNormResidue_mul_swap`.

**Existence for \(r\geq2\)** (`exists_isKPNormalizedIntegralSplitData_of_two_le`). Let \(\sigma_P\)
be the special linear Steinberg pushout `steinbergPushoutCocycle hc ψ` of rank \(r+1\). Its
coroot defects are \(H^{-1}\) (`steinbergPushout_rootCorootPowerDefect_eq_one_of_symbol`), so
they vanish on pairs of units and, for \(u\equiv1\pmod{\mathfrak p}\), on \((u,b)\) for every
\(b\), since \(u\) is an \(n\)-th power (`steinbergPushout_rootCorootPowerDefect_eq_one`). These
are the hypotheses of `tameIntegralSection` (module `TameIntegralSection`), which gives a
homomorphic section \(s\) of \(\sigma_P\) over \(\mathrm{SL}_{r+1}(\mathcal O)\). The determinant
embedding \(g\mapsto\mathrm{diag}(g,\det g^{-1})\) maps \(\mathrm{GL}_r(\mathcal O)\) into
\(\mathrm{SL}_{r+1}(\mathcal O)\), and the determinant twist \(H(\det g,\det h)^{c+1}\) vanishes
there; the Library's `kpIntegralSplitting` pulls \(s\) back to a homomorphic section of
`kpPullbackCocycle`, and `steinbergKPCocycle_equiv` transports it to the extension of \(\sigma\).
`LocalSplitData.ofPowerMapOpenAtOne` makes it local split data \(D\) with base
\(\mathrm{GL}_r(\mathcal O)\). The comparison equivalence multiplies the coefficient by that of the
normalized Bruhat lift of the determinant embedding (`steinbergKPCocycle_equiv_left`). The three
normalizations of `IsKPNormalizedIntegralSplitData` hold:

- Diagonal and permutation matrices are monomial, and the determinant embedding of a monomial
  matrix is monomial (`toGL_determinantEmbedding_monomialRepresentative`, with the permutation
  extended by `permSnoc`). On integral monomial matrices \(s\) is the normalized Bruhat section
  (`tameIntegralSection_eq_sectionMap`), so the lift is the distinguished section `sectionMap σ`.
- Upper unitriangular matrices have determinant one
  (`determinant_eq_one_of_mem_upperUnipotent`), so `determinantTwistedPullbackSplitting`
  pulls back the canonical splitting `splitUpperHom` to a splitting of the cover over the upper
  unitriangular group. By uniqueness of homomorphic sections over the unipotent radical
  (`blockUnipotentSplitting`, a `Unique` structure) it is the canonical splitting
  `upperUnipotentLift` whose range is the radical of `kpParabolicTriple` for the singleton block
  shape. On integral upper unitriangular matrices \(s\) equals `splitUpperHom`
  (`tameIntegralSection_eq_splitUpperHom`), so the lift lands in that radical.

**Existence for \(r=1\)** (`exists_isKPNormalizedIntegralSplitData_rankOne`). Every matrix of
\(\mathrm{GL}_1\) is diagonal, and `steinbergKPCocycle_diagonal` computes \(\sigma\) on diagonal
matrices as `torusPairing H c`, which is trivial on unit entries
(`torusPairing_eq_one_of_units`). So \(\sigma\) vanishes on \(\mathrm{GL}_1(\mathcal O)\) and the
distinguished section is a homomorphism there; the upper unitriangular group of \(\mathrm{GL}_1\)
is trivial.

**Uniqueness** (`eq_of_isKPNormalizedIntegralSplitData`, for any central cocycle of
\(\mathrm{GL}_r(F)\) with coefficients \(\mu_n(F)\)). Two normalized data have the same base, and
their lifts agree on integral diagonal and permutation matrices, where both are the distinguished
section, and on integral upper unitriangular matrices, where both lie in the range of the same
canonical splitting and project to the same matrix (`lift_eq_upperUnipotentLift`). An integral
matrix of \(\mathrm{GL}_r(F)\) is invertible over \(\mathcal O\) (`exists_integralUnitsMap_eq`).
The elements of \(\mathrm{GL}_r(\mathcal O)\) on which the two lifts agree form a subgroup
containing the invertible diagonal matrices and the upper transvections; it contains the lower
transvections \(1+cE_{ij}\), \(i>j\), because they are conjugates of upper transvections by the
permutation matrix of the transposition \((i\,j)\)
(`UpperTriangularMaximalSolvable.permutation_conjugate_transvection`). By the Library's
generation theorem for \(\mathrm{GL}_r\) of a local ring (`eq_top_of_diagUnit_transvectionUnit_mem`)
it is everything. Local split data are determined by their base and lift.
`existsUnique_of_exists_isKPNormalizedIntegralSplitData` combines this with existence.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §0.1,
  Proposition 0.1.2, pp. 42–43 (PDF pp. 9–10), and Proposition 0.1.3 with its proof and
  remarks, p. 44 (PDF p. 11). Remark 2 there is the generation argument for uniqueness. The
  proof of existence here does not follow the source, which cites Moore; it uses the lifted
  Iwahori subgroup and an integral Bruhat decomposition in the cover.
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
- C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publ. Math. IHÉS 35
  (1968), §11, pp. 54–56 (PDF pp. 50–52), the reference of Kazhdan and Patterson for the
  splittings.
  [DOI 10.1007/BF02698923](https://doi.org/10.1007/BF02698923)
