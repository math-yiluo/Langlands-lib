# Changing lifts of triangular lines

`IsLiftedTriangle` describes a continuous map into the pure archimedean subgroup whose projected matrix at the model place is `triangle a b z` in model coordinates, with every other projected matrix constant. The entries $a,b$ in this definition are the actual diagonal entries of the projection.

`continuous_lifts_differ` compares two continuous maps out of a preconnected space with a specified point. If they have the same infinite linear coordinates, their pointwise quotient takes values in the finite kernel of the pure archimedean projection. Indeed, the assembly description also gives identity components at the finite places. The finite kernel is discrete in the Hausdorff cover, so the quotient is constant. The adelic projection identifies this constant as a coefficient in the roots of unity.

For a `TriangleMatching` and a lift of the line with diagonal entries $a^n,b^n$, choose the other local cover elements by decomposing the value at zero. The path of the matching then has the same projected matrices. By the preceding observation and anti-genuineness, `IsLiftedTriangle.transfer` compares the two joint transfers by one constant character value.

At $a=b$, `IsLiftedTriangle.signed_cancel` deduces integrability and vanishing of the triangular integral for every such continuous lift. It assumes the signed mass relation and agreement of the matching operators at the chosen place, as in `jointTransfer_signed_cancel` for the particular path.
