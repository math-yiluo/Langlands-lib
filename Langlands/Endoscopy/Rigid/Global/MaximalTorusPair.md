# Restriction of a finite central quotient to maximal tori

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018), §4.4, uses the pairs associated with a maximal torus and its preimage in the simply connected cover in the proof of Proposition 4.4.1. `CompatibleChoices.torusPair` constructs the torus pair for any finite central quotient in characteristic zero, given compatible maximal tori in the two groups.

Write $q:G\to\bar G$ for the quotient by $Z$ and $S\to\bar S$ for its restriction. The factorization `centerInTorus` exists because the center lies in every maximal torus. The map $Z\to S$ is a monomorphism since its composite with $S\to G$ is one. On geometric points, canceling the two torus inclusions in the commuting square identifies the kernel of $S\to\bar S$ with the image of $Z$ in $S$.

Over the algebraic closure, `YbarTorsion.torus_surjective` gives surjectivity of the restricted map. For an arbitrary algebraically closed extension, `torusPair_valid` views the torus as a reductive group and applies `reductivePair_valid`. This passes through the scheme quotient and gives the exactness required in `IsTorusPair`, including over algebraic closures of completions.
