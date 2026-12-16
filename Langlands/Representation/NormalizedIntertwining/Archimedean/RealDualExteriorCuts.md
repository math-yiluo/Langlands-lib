# Support after cutting a centered segment at either end

Let $I,J$ be centered segment quotients of lengths $k+1,k+2$ for the same irreducible admissible real discrete-series block $\delta$. Fix a dual exterior degree $r$ and a complex trace shift $c$. For a parameter $\lambda$ in the central support of the tensor of $J$ with this coefficient, `RealDualExteriorCuts` gives both of the following decompositions of its multiset.

* Use $I$ shifted by $1/2$ and $\delta$ shifted by $-(k+1)/2$.
* Use $\delta$ shifted by $(k+1)/2$ and $I$ shifted by $-1/2$.

In each decomposition `DualExteriorCut` allows two degrees with sum $r$. It asks that the multiset be the union of the two shifted parameter multisets, with each parameter supported on its own block tensored with the dual exterior power in the corresponding degree and trace shift $c$. The two decompositions may use different degrees.

The proof of `dualExteriorCut_of_quotient` tensors a surjection from a two-block induction to $J$ with the identity of the exterior coefficient. The map remains surjective by `LinearMap.rTensor_surjective` and intertwines by `ModuleRep.tensorProduct_intertwines`. Consequently, the central annihilator of the tensored induction acts by zero on the tensored quotient. The support condition passes to the induction, where `realDualExteriorSupport` gives the cut. The surjections for the two choices of blocks and shifts come from `centeredSegmentBottomFusion` and `centeredSegmentTopFusion`. Equality of the total ranks and the singleton rank identity $1\cdot(n+1)=n+1$ transport their conclusions to the given blocks.
