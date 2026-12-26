# The numerical bounds of the characteristic-zero unit realization

This module proves `RealizationBoundsStatement` of
[UnitRealizationSteps](UnitRealizationSteps.md), as the theorem
`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization.realizationBounds`.
For a rank bound $n$ it takes $N$ to be `Weighted.eventualBound n` of
[GoodPrimeProof](../Weighted/GoodPrimeProof.md). For a nonarchimedean local
field $F$ of characteristic zero whose residue characteristic $p$ exceeds $N$,
and a nonstandard triple `T : Triple A B` with character ranks at most $n$ and
positive $p$-unit scales `T.b`, it proves the four conclusions: $2 < p$,
`WaldspurgerGood n p`, `T.j.LatticeCompatible p` and
`GoodResidueCharacteristic T.j` for the residue field.

All declarations are in `Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization`.

## The residue characteristic

The residue field is finite, so $p$ is prime (`CharP.prime_ringChar`).
`Weighted.good_of_eventualBound` gives $2 < p$ and `WaldspurgerGood n p` from
$p > N$.

## The lattice condition

The section `Lattice` compares the character lattices of a based datum `D`
inside its rational span `D.XQ`.

- `Weighted.PairedCut.pairing_rat` in [PairedRootScaling](../Weighted/PairedRootScaling.md):
  the rational pairing of rationalized elements is their integral pairing.
- `exists_ratMap_of_pairing`: a rational character whose pairings with all
  cocharacters are integers is the rationalization of an integral character.
  The proof expands it in the rationalization of a basis of `D.X` and reads off
  the coefficients by pairing with the dual basis of `D.Y`.
- `pairing_int_of_coroots`: when the coroots span the cocharacter lattice
  (`D.datum.corootSpan ℤ = ⊤`), integrality of the pairings with the coroots
  implies integrality on all cocharacters, by induction on the span.
- `mem_span_of_nsmul`: if $c$ is a natural number not divisible by $p$ and
  $1 \otimes c v$ lies in a $\mathbb Z_p$-submodule of
  $\mathbb Q_p \otimes_{\mathbb Q} V$, then so does $1 \otimes v$, since $c$ is a
  unit of $\mathbb Z_p$.
- `exists_int_prod_den`, `exists_int_prod_num`: for a finite family $b_j$ of
  rationals, the product of the denominators times any $b_k$ is an integer;
  if all $b_j$ are positive, the product of the absolute values of the
  numerators times any $b_k^{-1}$ is an integer. `not_dvd_prod`: a prime that
  divides no factor does not divide the product.

`latticeCompatible_of_coroots` takes an isogeny `ψ : Isogeny A B`, a bijection
`τ` of the index sets and rationals $b_i$ with
`ψ.push (ratMap A.Y (A.datum.coroot (τ i))) = b i • ratMap B.Y (B.datum.coroot i)`,
assumes that the coroots span both cocharacter lattices and that every $b_i$ is
a positive $p$-unit, and proves `ψ.LatticeCompatible p`: the
$\mathbb Z_p$-spans of the pulled-back characters of `B` and of the characters
of `A` agree. For the inclusion of the first span in the second, let $c$ be the
product of the denominators of the $b_i$, prime to $p$. For a character $x$ of
`B`, the rational character $c\,\psi^*(x)$ of `A` pairs integrally with every
coroot of `A`, by the transpose relation `ψ.transpose` and the scaling of
coroots; by the two integrality lemmas it is an integral character of `A`,
and `mem_span_of_nsmul` removes $c$. The reverse inclusion is symmetric,
with $c$ the product of the numerators, the inverse scaling
$b_i^{-1}\,\psi_*(\alpha^\vee_{\tau i}) = \alpha^\vee_i$ and the inverse of the
pull-back.

In `realizationBounds` the coroots span both cocharacter lattices because both
groups are simply connected
(`GaloisPinningData.corootSpan_eq_top_of_simplyConnected` applied to
`T.sc₁` and `T.sc₂`), and the scaling of coroots is the field `coroots` of the
triple. The prime-to-$p$ indices of `GoodPrime` then follow from
`Ngo.Nonstandard.padicComparison`, which identifies `GoodPrime T.j p` with
`T.j.LatticeCompatible p`.

## The Coxeter bounds

`GoodCharacteristic` for the residue field asks for $2h < p$, where $h$ is
`Ngo.coxeterBound` of the base. `Weighted.coxeterBound_le` bounds it by
$n(4n\,m_n) + 1$, with $m_n$ = `Weighted.minorBound n`, but only for root
data on `Fin r → ℤ`. The section `Rank` transports it.

- `Weighted.ContractedAdNilpotence.mapEquiv P e f g` from
  [ContractedAdNilpotence](../Weighted/ContractedAdNilpotence.md) is the equivalence
  of root pairings from `P` to its pushforward `P.map e f g` along a reindexing `e`
  and linear equivalences `f` and `g` of the weight and coweight lattices.
- `coxeterBound_le_rank` chooses an enumeration of the roots and bases of
  `D.X` and `D.Y`, both of rank $r$ = `finrank ℤ D.X` (the perfect pairing
  gives equal ranks, `Module.finrank_of_isPerfPair`), pushes the datum to
  `Fin r → ℤ`, and uses that `Ngo.coxeterBound_map` keeps the Coxeter bound of
  the transported base.

With $N = n + 1 + m_n + 3n(4n\,m_n)$ and $m_n > 0$, the inequality
$2(n(4n\,m_n) + 1) < p$ follows from $N < p$ by linear arithmetic, for both
groups, which gives the second disjunct of `GoodCharacteristic`.
