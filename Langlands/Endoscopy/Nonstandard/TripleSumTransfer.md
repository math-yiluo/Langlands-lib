# Stable sum matching, matched families and convergence for nonstandard triples

Module `Langlands.Endoscopy.Nonstandard.TripleSumTransfer` splits the matching
condition of `Langlands.Endoscopy.Nonstandard.TripleTransferStatement` into its
three separate assertions and states each one on its own. That statement is the
nonstandard transfer conjecture of Waldspurger, *L'endoscopie tordue n'est pas si
tordue, intégrales orbitales* (manuscript, 2006), §1.7, p. 15, with the
centralizer measures of §3.10, p. 39.

## The three parts of `LeviTriple.Matches`

Let `T` be a nonstandard triple, let `dg` and `dh` be ambient Haar measures, and
let `f` and `h` be tests. Take a regular toral point `X` whose stable class and
corresponding class `T.lieMap X` both have rational points. At such an `X`,
`LeviTriple.Matches dg dh f h` asserts three things:

1. There are stable families `D` of `X` and `E` of `T.lieMap X` whose centralizer
   Lie measures correspond under the identifications of centralizers
   (`LeviTriple.MatchedMeasures`).
2. For all such matched families, every rational orbital integral of `f` over
   `D` and of `h` over `E` converges absolutely (`StableFamily.Converges`).
3. For all such matched families, the stable sums agree: `D.sum f = E.sum h`.

## Definitions

- `LeviTriple.SumsMatch T dg dh f h` is part 3 alone, at every corresponding
  regular pair with nonempty rational classes.
- `TripleSumTransferStatement` is the existence half of the conjecture of §1.7
  in terms of stable sums with the §3.10 normalization. It covers every
  nonstandard triple `T : Triple A B` over a characteristic-zero
  nonarchimedean local field and every pair of ambient Haar measures `dg`, `dh`.
  It asserts:
  - every test `f` on the Lie algebra of `A` has a test `h` on that of `B` with
    `T.toLeviTriple.SumsMatch dg dh f h`;
  - every `h` has such an `f`.

  As in `TripleTransferStatement`, both directions are asserted for the same
  triple `T`.
- `TripleMatchedFamiliesStatement` is part 1, for every nonstandard triple and
  every pair of ambient Haar measures.
- `StableFamilyConvergesStatement` is part 2, for every stable class of a
  regular toral point (`ToralRegular X`). `TripleTransferStatement` needs
  convergence at `X` and at `T.lieMap X`, and `T.lieMap` preserves regularity.
- `TripleAssemblyStatement` asserts that the three statements above together
  imply `TripleTransferStatement`.

## Mathematical justification of the separate parts

`StableFamilyConvergesStatement` holds because:

- the rational orbit of a regular toral element is closed (the Library proves
  this as `Langlands.Endoscopy.Weighted.RationalLie.regularToralOrbitClosed`),
  so the orbit map embeds the quotient as a closed subspace
  (`Langlands.Endoscopy.Weighted.RationalLie.closedOrbitEmbedding`);
- the quotient measures of `QuotientIntegration.IsCompatible` are regular, so
  they are finite on compact sets.

So the orbit function of a compactly supported locally constant test is
integrable.

`TripleMatchedFamiliesStatement` combines three facts:

- a stable class contains finitely many rational orbits;
- Haar measures exist on the centralizer Lie algebra, the centralizer torus and
  the quotient;
- for regular semisimple points, the identification of centralizers is
  canonical, because the centralizers are tori.

This file states these assertions and proves none of them.
