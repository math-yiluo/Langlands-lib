# Geometric Frobenius on adelic transition classes

Let $X/k$ be a smooth separated curve over a perfect field with integral
Noetherian geometric curve. Choose coordinates at its closed places.
`CurveFrame.act` is the endomorphism of the restricted transition group
for a group scheme $G/X$ induced by a $k$-automorphism of $\bar k$.
On the family disc of $x$ it acts via the coefficient map on
$k(x)\otimes_k\bar k$ of the form $1\otimes\tau$. The indexing place
$x$ is unchanged, even when the branches above it are permuted.
`act_rational` and `act_integral` compute the action on the rational and
integral images, with local finite type of the geometric group for the
rational image.

Suppose now that $k$ is finite and $J/X$ is commutative, smooth and affine
after geometric base change, with an unframed Picard representation $P$.
For geometric Frobenius $\sigma$, `classMap_frobenius` proves

$$\mathrm{classMap}(\mathrm{act}(\sigma,a)) =
  \sigma(\mathrm{classMap}(a))$$

with the geometric point action on the right.

The curve automorphism preserves the generic point, so the composite of
the generic map with this automorphism factors through the local scheme at
the generic point. Monicity gives compatibility with all puncture maps.
Functoriality of the family disc and of puncturing gives the other squares.
These data define the diagram change used in `AdelicFrameChange`.
Its compatibility with restricting frames gives the two formulas for
rational and integral tuples. For the class formula, realize the original
tuple by a glued torsor. Its restriction along the coefficient change
realizes the transformed tuple, and the geometric point of that restriction
is the Frobenius translate by naturality of the classifying map.
