# A defining cocharacter for a composite twisted parabolic

`NestedTwistedCocharacterStatement` concerns two successive rational twisted
Levi charts $L$ and $Q$ with groups $G$, $M$ and $N$ over a topological field.
Write $i:M→G$ and $j:N→M$ for their Levi embeddings, $P_Q$ for the parabolic
of $Q$, and $U_L,U_Q$ for their respective radicals. The assertion asks for
a single cocharacter $ψ$ of $G$ with the following properties.

* The twisted adjoint automorphism at each nested point
  $L.\mathrm{chart}.j(Q.\mathrm{chart}.j(n))$ fixes $ψ$ as a morphism.
* The composite $i∘j$ represents the centralizer of $ψ$.
* The dynamic parabolic and unipotent subgroup of $ψ$ are respectively
  $i(P_Q)U_L$ and $i(U_Q)U_L$. These products give equality on points over
  every test scheme over the field.

This is an internal geometric step toward the construction of compatible
charts for descent. It combines the invariant cocharacters attached to
`LeviCoordinates` with the dominant combination construction for a
cocharacter of a dynamic Levi in `DynamicLeviCocharacterRealizationStatement`.
The fixedness condition keeps the twisted origins in the construction.
A compact subgroup, measures and height maps are separate data.
