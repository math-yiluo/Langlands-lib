# Topology of intertwining cells

The rational open cell theorem of `OpenCellPoints` gives an open embedding
\((p,v)\mapsto pv^{-1}\) from the dynamic parabolic and the opposite
contracting subgroup. Choose a cocharacter presenting the Borel and use
`RationalBorelOppositeDynamics` to identify the opposite subgroup. Transport
along the given homeomorphic group equivalence on rational points yields the
same open embedding for the point Borel and opposite radical.

For any representative \(n\), the intertwining radical maps to the opposite
radical by \(x\mapsto(n^{-1}xn)^{-1}\). This is a closed embedding since its
composite with the subgroup inclusion is a translate of a closed subgroup
inclusion followed by inversion. Take its product with the identity of the
Borel, apply the open cell embedding, and right translate by \(n^{-1}\). The
composite is \((p,x)\mapsto pn^{-1}x\). Its image is closed in an open
subspace, hence locally closed.
