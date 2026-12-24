# Spanning by varying a general linear slot

`classicalTensorGenerators` proves `ClassicalTensorGeneratorsStatement` for the p-adic block model used in the central character calculation of AGIKMS v3, Appendix A.6, Lemma A.6.1. The archimedean case is separate.

Choose an equivalence $q$ from the pullback of the Levi representation to the tensor model. Unpack the parameter hypothesis to obtain a general linear representation $A$ in the prescribed correspondence class and an intertwining equivalence $j:A\to W_k$. The equality of parameter matrices after pullback transports the signed coordinate condition at $(w,1)$.

By surjectivity of $q^{-1}$ and induction for both tensor products, it suffices to treat the vectors $q^{-1}((\bigotimes_i b_i)\otimes u)$. Hold $u$ and all $b_i$ with $i\ne k$ fixed. Replacing $b_k$ by $j(v)$ gives a linear map from $A$ to the tensor model by multilinearity. Transport it by $q^{-1}$. For the homomorphism inserting a group element in slot $k$ and applying $e$, this map intertwines the two actions. Indeed, the pure tensor action is the identity away from $k$, and in slot $k$ the required equality is precisely equivariance of $j$. The scalar $-I$ maps to the specified Levi element by construction. Taking $v=j^{-1}(b_k)$ recovers the desired vector in the generator set, so its span is the whole representation.
