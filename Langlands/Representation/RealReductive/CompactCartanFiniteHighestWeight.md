# Finite-dimensional compact highest-weight modules

`compactCartanGradingElement` identifies \(-iX\) with an element of the complex compact Cartan in the compact Lie algebra. The real part of its evaluation at a weight is the imaginary part of the weight evaluated at \(X\).

In a cyclic compact highest-weight module, ordered PBW words in negative compact root operators span the module. Each nonzero word vector has weight equal to the highest weight plus the sum of the root shifts in the word. Evaluation at any real Cartan element that is nonnegative on the positive compact roots is therefore bounded above by the highest weight's evaluation, with evaluations taken by imaginary part.

Local nilpotence for the simple root triples gives the weight reflection in each wall with negative coroot evaluation. Each such reflection increases evaluation at the chamber-defining Cartan element by at least the minimum positive simple root evaluation. The evaluation bound makes this process terminate at a dominant weight. Reflections preserve the squared norm for the negative trace form. Applying the upper evaluation bound at the trace-dual Cartan element of the dominant weight bounds its squared norm by that of the highest weight. This gives a lower bound for the grading, so only words of bounded length are needed.

`finiteDimensional_of_cyclic_compactCartanHighestWeight` proves this criterion with local nilpotence and an imaginary highest weight. `exists_finiteDimensional_compactCartanHighestWeightModule` applies it to the compact highest-weight quotient for a dominant analytically integral weight of a connected real reductive group.
