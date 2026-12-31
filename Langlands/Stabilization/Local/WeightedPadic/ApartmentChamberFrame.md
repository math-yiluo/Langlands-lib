# Chamber coordinates in a prescribed fixed apartment

`apartmentCenter t f` is the inverse image under $f$ of the common kernel of the relative roots for $t$. In `ApartmentChamberFrameStatement`, $t$ is a maximal split torus of the given Levi $M$ and $f$ identifies a Euclidean space with the fixed apartment for a based action on that torus.

The statement asks for a `ChamberFrame` on this subspace, with the roots, metric and fixed apartment already specified in the ambient group. In particular the subspace must be a Levi flat, the projected local heights must span it, and membership of a projected height in the relative space must detect the vanishing of the ambient twisted height. The pairing must agree with evaluation on the torus of each fixed rational character of $M$.

Write $E_M$ for evaluation against all rational characters of $M$ restricted to the torus. For every full apartment vector $x$ and every $y$ in the Levi flat, the specified projection must satisfy

$$
  \langle y,\operatorname{project}(E_M x)\rangle
     = \langle f(y),x\rangle_D.
$$

Here the right hand side uses the given metric on the full apartment. This identity expresses orthogonal projection onto the fixed central directions. This is an internal formulation for comparing heights at different levels of a chain of Levis using a single Euclidean metric.
