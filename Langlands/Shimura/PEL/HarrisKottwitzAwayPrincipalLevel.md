# Principal congruence tame levels

Let `Dat` be a prime-local Harris datum at a prime \(p\) with a chosen integer
reference lattice (`[Dat.ReferenceLattice]`). Write \(G\) for the group of tame
source automorphisms (`HarrisKottwitzPrimeLocalTuple.TameGroup D p`), and write
\(\Lambda\) for the away span `Dat.awayReferenceLattice` of the reference lattice
over the prime-to-\(p\) integral finite adeles. For \(m\in\mathbb N\), the Library's
`Dat.awayPrincipalCongruence m`
(`Langlands/Shimura/PEL/HarrisKottwitzPrimeLocalPrincipalReduction.lean`) is the
subgroup of those \(g\in G\) whose right action stabilizes \(\Lambda\) (in the
sense \(xg\in\Lambda \iff x\in\Lambda\)) and is trivial on \(\Lambda/m\Lambda\):
for every \(x\in\Lambda\), \(xg-x\in m\Lambda\). For \(m\neq 0\),
`Dat.awayPrincipalOpenSubgroup m`
(`Langlands/Shimura/PEL/HarrisKottwitzPrimeLocalCongruenceTopology.lean`) is this
subgroup as an open subgroup.

A tame level (`HarrisKottwitzPrimeLocalTuple.TameLevel D p`) is a compact open
subgroup of \(G\). Write \(\Gamma(m)\) for `Dat.awayPrincipalCongruence m`.
The Library already shows
(`exists_awayPrincipalLevel_le`) that every tame level contains a tame level
whose subgroup is \(\Gamma(k)\) for some \(k\) prime to \(p\), but it does not say
that \(\Gamma(m)\) is a tame level for every \(m\) prime to \(p\). This module
proves that it is.

Namespace `Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum`.
All three declarations take the Library's prime-to-\(p\) adelic comparison
`hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p` and an index
`m : Index (fun k : ℕ => Nat.Coprime k p)`, a positive integer prime to \(p\).

## Main declarations

- `isCompact_awayPrincipalCongruence hAway m`: the subgroup
  `Dat.awayPrincipalCongruence m.val` is a compact subset of \(G\).
- `awayPrincipalLevel hAway m : TameLevel D p`: the tame level whose open
  subgroup is `Dat.awayPrincipalOpenSubgroup m.val`; its compactness is the
  previous theorem.
- `awayPrincipalLevel_subgroup hAway m` (simp, by `rfl`): the subgroup of
  `Dat.awayPrincipalLevel hAway m` is `Dat.awayPrincipalCongruence m.val`.

## Proof of compactness

1. *Some principal congruence subgroup is compact.* \(G\) has a tame level
   \(U_1\) (the Library's `Nonempty` instance), and `exists_awayPrincipalLevel_le`
   gives \(k\) prime to \(p\) and a tame level \(W\) with subgroup \(\Gamma(k)\).
   Put \(q=km\), again positive and prime to \(p\). Since \(k\mid q\),
   `awayPrincipalCongruence_le_of_dvd` gives \(\Gamma(q)\subseteq\Gamma(k)\).
   \(\Gamma(q)\) is closed (it is an open subgroup), so it is a closed subset of
   the compact set \(\Gamma(k)\) and hence compact.
2. *Residues on a basis.* Let \(e_1,\dots,e_r\) be the basis
   `Dat.referenceAwayBasis` of \(\Lambda\), with coordinates
   `Dat.awayReferenceCoordinates`. To \(g\in\Gamma(m)\) attach the matrix
   \(c(g)\in(\mathbb Z/q)^{r\times r}\) whose entries are the residues modulo \(q\)
   (`awayIntegralResidue hAway q`) of the coordinates of \(e_i g\in\Lambda\).
   There are finitely many such matrices.
3. *Equal residues give the same coset of \(\Gamma(q)\).* Suppose
   \(g,g'\in\Gamma(m)\) and \(c(g)=c(g')\). Then every coordinate of
   \(e_ig-e_ig'\) has residue zero modulo \(q\), so it is \(q\) times an integral
   adele (`awayIntegralResidue_eq_zero_iff`), and \(e_ig-e_ig'\in q\Lambda\) for
   all \(i\). The map \(x\mapsto xg-xg'\) is linear over the integral adeles, so
   \(xg-xg'\in q\Lambda\) for every \(x\) in the span \(\Lambda\) of the
   \(e_i\). Applying the right action of \(g'^{-1}\), which preserves
   \(\Lambda\), gives \(x\,g'^{-1}g-x\in q\Lambda\) for all \(x\in\Lambda\). Since
   \(g'^{-1}g\in\Gamma(m)\) stabilizes \(\Lambda\), it lies in \(\Gamma(q)\).
4. *Conclusion.* For each matrix \(c\) attained by some element of \(\Gamma(m)\),
   choose such an element \(r_c\) (otherwise take \(r_c=1\)). By step 3, every
   \(g\in\Gamma(m)\) lies in \(r_{c(g)}\Gamma(q)\), so \(\Gamma(m)\) is contained in
   the finite union of the translates \(r_c\Gamma(q)\). Each translate is compact
   by step 1, so the union is compact. Since \(\Gamma(m)\) is closed (it is an
   open subgroup), it is compact.

This is the usual argument that \(\Gamma(km)\) has finite index in
\(\Gamma(m)\); the module does not state that index bound separately.
