# The stack of Higgs pairs with given characteristic

Let $X$ and $A$ be schemes over $B$. Take a group scheme $G$ on $X$, a
$G$-scheme $V$ over $X$, an invariant map $\chi:V\to C$ over $X$ and a
parameter $a:A\times_B X\to C$ over $X$. For the twisted Lie and
Chevalley schemes this gives the fibre of the characteristic morphism
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.2.1–4.2.3
and 4.3.2. The parameter scheme can be any test scheme of the base of
sections.

On a scheme $T\to A$, `higgsFiberStack X a χ h` consists of the pairs on
$T\times_B X$ whose characteristic equals the pullback of $a$.
`testParameter_natural` and `characteristicParameter_restrict` make the
equality stable under restriction. The inclusion `higgsFiberInclusion`
into the base change of the stack of all pairs retains every arrow between
such objects. The fibres are groupoids. The equivalence
`higgsFiberStackEquivalence` identifies each one with `HiggsFiber` for
the restricted parameter by restricting both functors and comparison
isomorphisms of `higgsStackEquivalence` to the full subcategories.

For affine $G$ over $X$, `higgsFiberStack_isGroupoidStack` includes
effective fppf descent. Indeed the stack of all pairs has fppf descent
after base change to $A$. Isomorphic pairs have the same characteristic,
and equality of two parameters can be checked on a covering sieve by
separatedness of the base sheaf pulled back to $A$
(`parameter_ext_of_sieve`). Thus `FamilyCondition.isStack` applies. This
argument requires no representing scheme for the base sheaf. The stack
condition alone does not assert algebraicity or properness of the fibre.
