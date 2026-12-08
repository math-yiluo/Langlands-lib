# The normal cover of a tame Hecke intersection on the special fibre

Let \(W=U\cap gUg^{-1}\) be the tame Hecke intersection and \(V\subseteq W\) the refinement normal in \(U\) from `cmSmallTameHeckeRefinement`. The inclusion \(V\subseteq W\) induces a finite geometric torsor over the \(W\)-level place model by `cmIntegralTraitNormalTorsor`. Its group is the residual group at the corresponding product levels. `cmTameHeckeSpecialRefinement` restricts this torsor to the geometric special fibre using `placeSpecialAction`.

The forgetting leg factors through \(W\) by the inclusion identity in `cmSmallTameHeckeRefinement_left`. The transporter leg is defined by the composition through \(W\). Applying the trait-model functor and then taking closed or geometric special fibres preserves these compositions. Consequently both legs of the refined geometric correspondence are obtained by composing the legs at the intersection with the projection of the torsor.
