# Restriction and extension of analytic functions along a graph

`AnalyticGraph` describes a continuous map that is the graph of an analytic
tuple in affine coordinates. A linear change of coordinates identifies the
ambient affine space with the product of the horizontal and vertical spaces.

Restriction composes an ambient analytic function with the graph map.
Evaluation at points establishes that this operation is a ring homomorphism
and commutes with restriction between opens. It therefore defines a morphism
from the ambient ring sheaf to the direct image of the source ring sheaf.
Conversely, an analytic function on a source open extends to the cylinder over
that open by composition with the horizontal projection. Its restriction to
the graph is the original function on the inverse image.

The vertical coordinate differences generate the kernel of restriction
locally on the cylinder. Near a graph point, division uses the analytic
difference of the function and its value along the graph. Away from the
graph, a nonzero vertical difference has an analytic reciprocal on a
smaller open.

These are the local scalar operations for the graph construction in Cartan's
proof of Theorem B. [Cartan, *Variétés de Stein*, exposé 19, § 3](https://numdam.org/item/SHC_1951-1952__4__A19_0/).
