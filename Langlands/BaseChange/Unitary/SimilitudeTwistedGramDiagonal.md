# The prescribed value of the cyclic product

`IsGramDiagonal` describes a lift of the ordinary element $g$ to the product of centralizer units and scalars. Its first component maps to $g$ and its second to the multiplier of $g$. Such a lift exists because $g$ commutes with itself. It is compatible with scalar extension and lies in the kernel of the resolution by the identity $gg^*=\mu(g)$.

For a twisted Gram witness, multiply $Wy=b\sigma(W)$ along the orbit, retaining the order in the noncommutative algebra. The last factor is $\sigma^l(W)=W$. Cancelling it and using the norm conjugacy equation gives $g$ as the image of the product of the translates of $b$. The centralizer inclusion is injective, and the product of multipliers is already prescribed by the witness. Together these give `TwistedGramWitness.isAmbientCyclicNorm`.
