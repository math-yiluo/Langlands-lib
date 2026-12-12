# Positive roots and reflections of the adjoint Borel model

The generic cocharacter orients the relative roots of the adjoint group and identifies its positive roots with the weights of the Borel. The finite enumeration `rootIndex` selects the positive roots whose doubles are absent. When a positive root has a double, the absence of a fourth multiple puts that double in the enumeration. The relative Weyl action preserves the roots and commutes with doubling, so it preserves nonmultipliability. Every nonmultipliable root or its negative occurs in the enumeration.

The derivative of the Borel inclusion identifies its Lie algebra with the nonnegative weight span of the ambient Lie algebra. For each nonnegative weight the derivative therefore restricts to a linear equivalence of the two weight spaces. The equality `finrank_weightSpace_borel` follows by taking dimensions.

The integral reflection representative acts on characters by the root and coroot formula. Characters separate automorphisms of the split torus, so this action identifies the torus automorphism with `latticeReflectionIso`. Acting on cocharacters then gives `cocharacter_reflection`. These constructions use the relative root system and its Weyl action as in Borel–Tits, *Groupes réductifs*, §5, pp. 95–101. [Borel–Tits](https://www.numdam.org/article/PMIHES_1965__27__55_0.pdf)
