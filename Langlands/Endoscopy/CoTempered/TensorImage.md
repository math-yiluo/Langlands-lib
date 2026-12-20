# Tensor coordinates for the two long images

AGIKMS, Theorem 6.5.1, uses the image of a long intertwiner inside the maximal induction. For the compatibility with the paired operator, the quotient is needed on both sides of the diagram and in common coordinates. `Mixed.UpperSeries.TensorImage` gives a calculation in the maximal Levi that supplies this compatibility.

Write $q\colon V\to X$ and $p\colon T\to Y$ for surjective linear maps. The model gives tensor coordinates on the inner source and target and an identification $e$ of the inducing space for the maximal parabolic with $X\otimes Y$. It specifies embeddings $i$ and $k$ of these factors. The formulas for the inner long operator $J$ and the image map $j$ are required only on pure tensors. In the indicated coordinates they send
$$
 v\otimes t\longmapsto i(qv)\otimes k(pt),\qquad
 x\otimes y\longmapsto ix\otimes ky,
$$
respectively.

`embed_apply` and `factor` extend these identities by tensor product extensionality. Over the complex numbers $i\otimes k$ is injective and $q\otimes p$ is surjective. Hence $j$ is injective and its range is exactly the range of $J$. This supplies `Inner` with a range equality. `inner_q` cancels $j$ to identify the quotient obtained from that range equality with $q\otimes p$ in the given coordinates. `quotient` evaluates the induced quotient at the outer argument after expanding the direct induction into its iterated model.

`middle` induces the inner identification between the two sources and returns to the direct induction. Expanding again cancels the last change of coordinates. Consequently, if the inner identification acts by $\tau\otimes 1$ on pure tensors, `middle_map` gives the same formula on every slice.

`WeylDiagram.Slices.ofTensor` uses the projection of the specified general linear standard module for $q$ and its Whittaker operator for $\tau$. The residual projection must be surjective. The two quotients and the middle map of the diagram must agree with the induced constructions. The tensor coordinates, inner maps and their formulas on pure tensors are inputs. In particular the calculation does not prove the long operator factorizations for individual classical groups.
