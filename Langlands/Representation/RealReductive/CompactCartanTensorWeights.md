# Highest weights in a tensor product at a compact Cartan

`compactCartanHighestWeightSpace` takes the intersection of a simultaneous compact Cartan weight space and the kernels of a specified set of root spaces. Choosing the positive compact roots gives the highest weight vectors for the compact Lie algebra.

`mem_compactCartanWeightSpace_root_apply` derives the Cartan weight of the
image of a weight vector under a root operator from the Lie bracket.

The tensor-product assertion used in Knapp, *Representation Theory of Semisimple Groups* (1986), printed p. 462 and Chapter IV, Problem 13, follows by taking coordinates in a weight basis of the second factor. Each coordinate of a tensor of weight \(\nu\) at a second-factor basis vector of weight \(\eta\) has weight \(\nu-\eta\). At a coordinate of minimal second-factor weight along a positive chamber element, every root action on the second factor has zero contribution. Thus if the tensor is a highest weight vector, its minimal coordinate is a highest weight vector for the first factor. Taking a nonzero such coordinate shows that each occurring highest weight in the tensor product is a highest weight of the first factor plus a weight of the second.

The module also constructs a finite weight basis from the spanning hypothesis for the weight spaces, by choosing a maximal independent subset of the weight vectors.
