# One normalization for the ordinary centralizer

`SimilitudeCentralizerBoxNormalization` starts with an ordinary adelic point, Haar measure on its centralizer, finite local orbital measures, a tensor level and a finite set $R$. It asks for a compact archimedean set $A$ and a Haar measure on the archimedean centralizer. The box cut out by $A$ and all finite levels must have strictly positive real mass, equal after complexification to the archimedean centralizer mass of $A$ times the product of the local centralizer masses of the levels at $v\in R$.

This derived normalization isolates the scalar choice needed to cancel the box mass in `SimilitudeAdelicBoxProduct`. It comes from choosing a compact neighbourhood of the identity at infinity, using compactness and openness of the finite product, and rescaling a Haar measure. The archimedean measure can depend on $R$.
