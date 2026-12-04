# Multiplicity one for products of genuine representations of covers of GL_r

This file states Kaplan, Lapid and Zou, Lemma 5.8, for the Kazhdan–Patterson covers, as
the proposition `KPProductMultiplicityOneStatement`. It states the lemma and does not
prove it.

## Data

The covers are those of `KPTwoSegmentProductStatement`, with the same quantifiers:

* a nonarchimedean local field \(F\) in a universe `u`;
* \(n\) with `NeZero n`, a primitive \(n\)-th root of unity, `(n : F) ≠ 0`, and `hA`;
* the Hilbert pairing `KTheory.hilbertNormResiduePairing hζ` or its inverse, as `H`;
* the parameter \(c\in\mathbb Z\) and the Steinberg data `hc`, `ψ` with
  `ψ s (typeASteinbergDefect α x y) = H⁻¹ x y`;
* the cocycles \(K_s\), `steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`, and the covers
  \(G_s=(K_s)\cdot\mathrm{determinantTwist}(H,c)\) of \(\mathrm{GL}_s(F)\);
* local split data `D s` for every \(s\) and a faithful coefficient character `ε`.

Further data:

* a block shape \(B\) of \(r\) with `0 < B.length`;
* irreducible genuine smooth representations \(\pi_i\) of \(G_{B.size\,i}\);
* a map of extensions `m` from `blockLeviCocycle B (fun i => K (B.size i)) H c` to \(G_r\);
* a character \(\omega\) of the centre of \(G_r\);
* a genuine representation \(\tau\) of the covered standard Levi of \(B\) with
  `IsGenuineMetaplecticTensorProduct … π ω τ`.

The last is the representation \((\pi_1\otimes\cdots\otimes\pi_k)_\omega\) of the paper; the
predicate includes irreducibility of \(\tau\).

## Hypothesis

The tail condition is stated with `IsKPWeakCuspidalSupport` and `KPJacquetTailAvoids` from
`KPWeakCuspidalSupport`. For every block `i` and every family `T` of multisets of weak
equivalence classes with `IsKPWeakCuspidalSupport (π j) (T j)` for all `j > i`, the condition

```
KPJacquetTailAvoids (π i) (∑ j ∈ Finset.univ.filter (i < ·), T j)
```

must hold. Unfolded:

* no weak cuspidal support of \(\pi_i\) is contained in \(\sum_{j>i}T_j\) (the one-block
  composition of \(r_i\));
* for every composition \((b,t)\) of \(r_i\) with \(b,t>0\), let \(\sigma\) be a subquotient
  of the normalized Jacquet module of \(\pi_i\) along \((b,t)\) that is a metaplectic tensor
  product \((\sigma_1\otimes\sigma_2)_{\omega_i}\) of irreducible \(\sigma_1,\sigma_2\). Then
  no weak cuspidal support of \(\sigma_2\) is contained in \(\sum_{j>i}T_j\).

The weak cuspidal support of the paper (§5.4) is the multiset \([\rho_1]+\dots+[\rho_k]\) of
weak equivalence classes (`IsKPWeaklyEquivalent`) of the factors of a cuspidal pair
\((G_\beta,(\rho_1\otimes\dots\otimes\rho_k)_\omega)\) whose induction contains the
representation. `IsKPWeakCuspidalSupport X S` says that \(S\) arises in this way from some
cuspidal pair of \(X\), with the cuspidal pairs of `KPCuspidalSupportStatement`. The page of
`KPWeakCuspidalSupport` explains the encoding.

The paper's hypothesis is
\(\mathrm{WCusp}(\sigma_2)\not\le\sum_{i<j\le k}\mathrm{WCusp}(\pi_j)\). The statement
quantifies over all weak cuspidal supports and all factorizations
\(\sigma=(\sigma_1\otimes\sigma_2)_{\omega_i}\). By Proposition 5.6 and the uniqueness of
metaplectic tensor factors up to weak equivalence, each of these is unique where the paper
uses it, and then the two hypotheses agree.

## Conclusions

Write \(I=i_B(\tau)\) for `kpNormalizedInduction`, \(\bar I=\bar i_B(\tau)\) for
`kpOppositeNormalizedInduction` and \(r_B\) for `kpNormalizedJacquet`, all on \(G_r\) with the
topology of `D r`. Multiplicities are `HasJordanHolderMultiplicity`: some composition series
has exactly that many factors equivalent to the given representation.

1. \(\tau\) occurs with multiplicity one in \(r_B(I)\).
2. There is an irreducible smooth representation \(X\) of \(G_r\) with an injective
   intertwiner into \(I\) (`SmoothRep.IsSubrepresentation`). Every irreducible smooth
   representation \(Y\) of \(G_r\) with an injective intertwiner into \(I\) is isomorphic to
   \(X\), and \(X\) occurs in \(I\) with multiplicity one.
3. There is an irreducible smooth representation \(X\) of \(G_r\) with a surjective
   intertwiner from \(\bar I\) (`SmoothRep.IsQuotient`). Every irreducible quotient of
   \(\bar I\) is isomorphic to \(X\), and \(X\) occurs in \(\bar I\) with multiplicity one.

\(X\) and \(Y\) range over all smooth complex representations of \(G_r\) with carriers in
`Type u`, not only genuine ones. Subrepresentations and quotients of the genuine
representations \(I\) and \(\bar I\) are genuine anyway.

## Omitted part

The last sentence of the lemma also asserts \(\mathrm{JH}(i_B(\tau))=\mathrm{JH}(\bar
i_B(\tau))\). The paper derives this from Proposition 5.2(5), proved through the Langlands
classification for covers. This statement does not include it.

## Source

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local field*,
Represent. Theory 27 (2023), §5.4–§5.5, Lemma 5.8 (printed p. 1071). The paper derives the
lemma from the coordinate version of the geometric lemma (Zelevinsky, *Induced
representations of reductive p-adic groups. II*, §1.6), as in Mínguez, *Sur
l'irréductibilité d'une induite parabolique*, Proposition 2.1 and Corollaire 2.2.
