# Separating simple Harish-Chandra modules by polynomials in the actions

`wordAction` evaluates the free algebra on the disjoint union of the compact group and the complex Lie algebra. The generators act by the two given actions, using `GKModuleDensity.gens`. Evaluation commutes with intertwiners and preserves every jointly stable subspace.

## Separation

`exists_wordAction_fix_and_kill` gives a polynomial fixing a prescribed nonzero vector $x$ of a simple module $X$ and killing a prescribed finite-dimensional subspace of an inequivalent simple module $S$.

For one nonzero vector $s$ of $S$, consider the maps taking a polynomial to its value on $s$ and on $x$. Both maps are onto by irreducibility. If the kernel for $s$ were contained in the kernel for $x$, the second map would descend to a surjective intertwiner from $S$ to $X$. Its kernel would be zero by simplicity, contrary to inequivalence. Hence some polynomial kills $s$ while sending $x$ to a nonzero vector. A further polynomial takes this image back to $x$. Apply this argument successively to the images of a finite spanning set to obtain simultaneous annihilation.

## A criterion for primary composition factors

`hasPrimaryCompositionFactors_of_word_nilpotence` applies the separation result to each cover $U\lessdot V$ of jointly stable subspaces of an arbitrary module $M$. Suppose that for each $x$ of $M$ there is an endomorphism $P$ fixing $x$ and preserving all jointly stable subspaces, and a finite-dimensional subspace $W$ of $S$ such that $P a$ acts nilpotently on $M$ whenever $a$ kills $W$ in $S$.

Choose $x$ in $V$ outside $U$. If the simple quotient $V/U$ were inequivalent to $S$, separation would supply $a$ fixing the class of $x$ and killing $W$. Every power of $P a$ would then fix the same nonzero class, contradicting nilpotence. This argument uses `isIrreducibleGKModule_stableQuotient_of_covBy` and requires no finite length hypothesis on $M$.
