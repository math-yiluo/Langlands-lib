# Embeddings at a common unramified place

This local class field argument applies to two cyclic number-field extensions with unramified completions over the same finite place. In the p-adic realizations of `UnramifiedUnitNorm`, the absolute ramification indices of the base and upper fields agree. `unramifiedNormMembership` characterizes each norm subgroup by divisibility of the normalized order by the completed degree. Divisibility of degrees therefore gives reverse inclusion of norm subgroups.

The completed extensions are abelian by `completion_isAbelianGalois`. The order reversal theorem `LocalClassFieldTheory.nonempty_algHom_of_normSubgroup_le` gives an embedding over the base completion. When the larger extension has a unique place above the base place, composition with the smaller field's completion map and the inverse of `finiteTensorMap` gives an embedding into the scalar extension of the larger field.
