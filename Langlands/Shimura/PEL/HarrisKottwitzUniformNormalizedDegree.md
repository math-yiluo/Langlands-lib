# A normalized degree index independent of the prime

For a prime-local Harris datum `Dat` at a prime \(p\), a normalized degree
index (`HarrisKottwitzPrimeLocalDatum.IsNormalizedDegreeIndex`,
`Langlands/Shimura/PEL/HarrisKottwitzPrimeLocalNormalizedDegree.lean`) is a
number \(d\) such that every normalized polarization of every lattice
realization of an away frame has degree \(d^2\). The Library's
`exists_pos_isNormalizedDegreeIndex` produces such a \(d\) by reading it off one
realization, so it says nothing about how \(d\) depends on \(p\). This module
computes a normalized degree index from the integer trace form on the
reference lattice \(L\subset A\) alone: \(\max(1,\lfloor\sqrt M\rfloor)\), where
\(M\) is the number of elements of the right radical of that form modulo
\(c\,n_0\) for all \(c>0\), and \(n_0\) is prime to \(p\). These hypotheses
involve only \(L\), its integer trace form and \(n_0\), not \(p\) otherwise.

Mathematically this is the familiar fact that the degree of a polarization
whose Tate module pairing is the base change of a fixed integral form on
\(L\) is the order of the discriminant group of that form [Kottwitz, *Points
on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992),
§5, where the polarization is prime to \(p\)]: the kernel of the polarization
is measured modulo a level, and the right radical of a nondegenerate integer
form modulo \(c\,n_0\) no longer depends on \(c\) once \(n_0\) annihilates the
discriminant group. The module proves this stabilization and the comparison
between \(L\) and its away span; it does not identify \(M\) with the order of
the discriminant group.

Throughout, `RightRadicalMod b n`
(`Langlands/AbelianScheme/Tate/AwayWeilDegree.lean`) is the set of classes
\(y \bmod nR\) of right vectors such that \(b(x,y)\) is divisible by \(n\) for
every \(x\).

## Comparing right radicals

Namespace `Langlands.AbelianScheme.Tate`.

- `natCard_rightRadicalMod_eq_of_comparison β ψ ι c n hc hadd hsurj hinj hdiv hext`:
  let \(\beta\colon L\times L\to Z\) and \(\psi\colon M\times M\to Z'\) be pairings
  of abelian groups, \(\psi\) additive in the right variable, \(\iota\colon L\to M\)
  and \(c\colon Z\to Z'\) additive with \(\psi(\iota x,\iota y)=c(\beta(x,y))\).
  Suppose \(\iota\) induces a bijection \(L/nL\to M/nM\) (`hsurj`: every \(w\)
  is \(\iota y+n w'\); `hinj`: \(\iota x\in nM\) implies \(x\in nL\)), that
  \(c(z)\in nZ'\) implies \(z\in nZ\) (`hdiv`), and that if \(\beta(L,y)\subseteq
  nZ\) then \(\psi(M,\iota y)\subseteq nZ'\) (`hext`). Then the right radicals of
  \(\beta\) and \(\psi\) modulo \(n\) have the same number of elements
  (`Nat.card`).

  Proof: the map \(L/nL\to M/nM\) induced by \(\iota\) is injective by `hinj`
  and sends the radical of \(\beta\) into that of \(\psi\) by `hext`. A radical
  class of \(\psi\) is represented by \(\iota y+nw'\) by `hsurj`; then
  \(c(\beta(x,y))=\psi(\iota x,\iota y)\) is divisible by \(n\) in \(Z'\), so
  \(\beta(x,y)\) is divisible by \(n\) by `hdiv`, and \(y\) is a radical class
  of \(\beta\) mapping to the given one. The equivalence gives equal
  cardinalities.

## Stabilization for integer forms

Let \(L\) be a free abelian group of finite rank and \(\beta\) a
nondegenerate \(\mathbb Z\)-bilinear form on \(L\)
(`LinearMap.BilinForm ℤ L`, `LinearMap.BilinForm.Nondegenerate`).

- `exists_pos_forall_exists_eq_mul β hβ`: there is \(n_0>0\) such that for
  every linear functional \(\varphi\colon L\to\mathbb Z\) there is \(y\in L\)
  with \(\beta(x,y)=n_0\,\varphi(x)\) for all \(x\). Proof: with \(G\) the Gram
  matrix of \(\beta\) in `Module.finBasis ℤ L`, \(\det G\neq 0\) by
  nondegeneracy, and \(n_0=|\det G|\). The vector
  \(Y=\operatorname{sign}(\det G)\cdot\operatorname{adj}(G)\,\Phi\), with
  \(\Phi_i=\varphi(b_i)\), satisfies \(GY=|\det G|\,\Phi\), and \(y=\sum_i Y_i b_i\)
  works.
- `natCard_rightRadicalMod_mul_eq β hβ hn₀ hrep hc`: if \(n_0>0\) has the
  property above (`hrep`) and \(c>0\), the right radicals of \(\beta\) modulo
  \(c\,n_0\) and modulo \(n_0\) have the same number of elements. Proof:
  \(y\mapsto cy\) induces an injective map \(L/n_0L\to L/cn_0L\) (since \(L\) is
  torsion free) sending the radical modulo \(n_0\) into the radical modulo
  \(cn_0\). For a radical vector \(Y\) modulo \(cn_0\), the functional
  \(\varphi(x)=\beta(x,Y)/(cn_0)\) is linear; `hrep` gives \(y\) with
  \(\beta(x,y)=n_0\varphi(x)\), so \(\beta(x,cy-Y)=0\) for all \(x\), whence
  \(cy=Y\) by nondegeneracy, and \(y\) is radical modulo \(n_0\).
- `exists_natCard_rightRadicalMod_mul_eq β hβ`: **stabilization**. There is
  \(n_0>0\) such that, for every \(c>0\), the right radical of \(\beta\) modulo
  \(c\,n_0\) has as many elements as the right radical modulo \(n_0\). This
  combines the two previous results.

## From the away span to the reference lattice

Namespace `Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum`,
for a datum `Dat` with a chosen reference lattice (`[Dat.ReferenceLattice]`).
Write \(R=\mathbb A^{\infty,p}\) for the prime-to-\(p\) finite adeles,
\(R_0\) for its integral elements, \(\Lambda=\)`Dat.awayReferenceLattice` for
the \(R_0\)-span of \(1\otimes L\) in \(R\otimes_{\mathbb Q}A\), and
`Dat.awayReferencePairing` for the base-changed trace form on \(\Lambda\) with
values in \(R_0\).

- `referenceInclusion` (the record's definition): the additive map
  \(L\to\Lambda\), \(x\mapsto 1\otimes x\).
- `awayReferenceCoordinates_referenceInclusion y i`: the coordinates of
  \(1\otimes y\) in \(\Lambda\) (`awayReferenceCoordinates`,
  `Langlands/Shimura/PEL/HarrisKottwitzPrimeLocalSourceResidues.lean`) are the
  integer coordinates of \(y\) in `Module.finBasis ℤ L`.
- `natCard_rightRadicalMod_awayReferencePairing hAway k`: for every level
  index \(k\) prime to \(p\) (`Index Away`), the right radical of
  `Dat.awayReferencePairing` modulo \(k\) has as many elements as the right
  radical of the integer trace form `Dat.referenceLatticePairing` on \(L\)
  modulo \(k\). Proof: `natCard_rightRadicalMod_eq_of_comparison` with
  \(\iota=\)`referenceInclusion` and \(c\) the cast \(\mathbb Z\to R_0\). The
  residue map `awayIntegralResidue hAway k` \(\colon R_0\to\mathbb Z/k\) (whose
  kernel is \(kR_0\), `awayIntegralResidue_eq_zero_iff`) gives the
  divisibility transfer `hdiv` and, coordinatewise, the bijection
  \(L/kL\cong\Lambda/k\Lambda\). The extension `hext` holds because \(\Lambda\)
  is the \(R_0\)-span of \(1\otimes L\) and the pairing is \(R_0\)-linear in the
  left variable (induction on the span).

## A normalized degree index

With `P : Prerequisites`, `hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p`
and `compatibility : RelativeFiniteWeilTransitionStatement`:

- `isNormalizedDegreeIndex_of_natCard_rightRadicalMod P hAway compatibility hn₀ hn₀p hM`:
  let \(n_0>0\) be prime to \(p\) and \(M\) a number such that the right
  radical of `Dat.referenceLatticePairing` modulo \(c\,n_0\) has \(M\) elements
  for every \(c>0\). Then \(\max(1,\lfloor\sqrt M\rfloor)\) is a normalized
  degree index of `Dat`.

  Proof: given a normalized polarization \(N\), the Library's
  `exists_integralInverse` gives \(k\) prime to \(p\) and \(g\) with
  \(N g=k\) and \(g N=k\). Then \(N(n_0g)=kn_0\) and \((n_0g)N=kn_0\), so
  `geometricDegree_eq_card` at the level \(kn_0\) (prime to \(p\)) gives degree
  \(=\#\)radical of `awayReferencePairing` modulo \(kn_0\), which is \(M\) by
  `natCard_rightRadicalMod_awayReferencePairing` and `hM` with \(c=k\). The
  Library's `exists_pos_hasDegreeSquare` gives \(d>0\) with degree \(d^2\), so
  \(M=d^2\) and \(\max(1,\lfloor\sqrt M\rfloor)=d\).

The hypothesis `hM` is of the form produced by
`exists_natCard_rightRadicalMod_mul_eq` (with \(M\) the size of the radical
modulo \(n_0\)), applied to a nondegenerate integer form whose restriction to
\(L\) is `Dat.referenceLatticePairing`; the nondegeneracy of that form is not
proved in this module.
