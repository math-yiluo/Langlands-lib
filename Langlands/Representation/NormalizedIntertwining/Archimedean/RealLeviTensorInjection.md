# Combining two injections into tensor products

The reduction from (12) to (13) in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, I.7, pp. 630–631, uses the tensor product of the two inducing factors. This module gives the linear algebra for the case where the two translated factors embed.

Given identifications $X\simeq V\otimes W$ and $X'\simeq V'\otimes W'$, maps $i:V'\to V\otimes E$, $j:W'\to W\otimes H$ and $k:E\otimes H\to F$, `realLeviTensorInjection` maps $X'$ to $X\otimes F$. It applies $i\otimes j$, interchanges the middle factors, then applies the inverse identification and $k$. Over the complex numbers tensoring preserves injections, so the resulting map is injective if all three input maps are. An operator on $F$ killing the image of $k$ also kills the coefficient in the combined map.

`RealLeviTensorInjectionStatement` states compatibility with the sum of the infinitesimal actions, allowing the same additional scalar on $X$ and $X'$. The proof expands the four individual terms on pure tensors and extends by tensor induction. `realLeviTensorInjection_compact` gives the corresponding multiplicative identity by the same tensor permutation.
