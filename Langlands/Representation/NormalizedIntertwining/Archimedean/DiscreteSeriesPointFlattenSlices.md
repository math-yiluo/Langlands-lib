# Flattening grouped covariant slices

`FlattenGroupedInductionStatement` gives one direction of induction in stages for normalized induction on \(\mathrm{GL}_N(F)\) over an `RCLike` field with a supplied smooth compact Iwasawa factor. Fix a contiguous refinement with complex outer parameters \(s_i\) and real inner exponents \(v_{ij}\). If a smooth right \(K\)-finite function is invariant under the outer unipotent radical and every character-normalized outer Levi slice lies in the span of products of inner covariant functions at \(v_{ij}\), it belongs to the \(K\)-finite flattened induction at \(s_i+v_{ij}\).

A flattened unipotent element decomposes as an outer unipotent element times a block-diagonal lift of inner unipotent elements. The outer invariance and inner covariance give invariance under the flattened radical. The inducing character factors through the two stages, so on the flattened Levi each outer product gives a product of inner slices. Expanding their finite product spans gives the flattened Levi slice condition. The smooth finite covariance criterion then gives membership in the flattened induced module.

The calculation concerns the contiguous regrouping of inductions in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.8(ii), printed pp. 635–638.
