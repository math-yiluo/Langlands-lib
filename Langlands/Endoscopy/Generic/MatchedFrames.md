# Matching the Whittaker lattice and the centralizer frame

`MatchedFramesStatement` links the regular nilpotent normalization in
AGIKMS, arXiv:2410.13504v3, Appendix D.3, to the lattice computation of
incident orbital masses. It treats two matrix groups.

* `EvenMatchedFrames` uses the determinant-one isometries of
  $H^m ⊥ ⟨2,-2d⟩$ over a `PadicField` with its given topological data.
  The point $x$ is half the shift of `EvenShift`. It is nilpotent,
  has nonzero power $2m$ and satisfies `EvenNegative`.
* `UnitaryMatchedFrames` uses the quasi-split unitary group of size
  $n+1$ for a nonsquare parameter over a characteristic-zero
  nonarchimedean local field. The point $x$ is the lower shift with
  unit subdiagonal. It is nilpotent with nonzero $n$-th power.

Use the stated topological and Borel structures. Fix group Haar measure,
additive Haar measure $dY$ on the Lie algebra and a matrix exponential
chart $e$ taking zero to the identity. There is a positive rescaling of
the group measure that is right invariant and agrees with $dY$ under
all conjugates of $e$ on sufficiently small compact open sets. This
rescaling works for every unitary additive character $ψ$ and scale
$c ∈ F^×$ of the respective `lieTrace` form.

For each such pair the scaled form $β$ is symmetric and nondegenerate.
There is a compact open additive subgroup $L$ such that the commutator
$D y = x y - y x$ has rank $2m(m+1)$ or $(n+1)n$, respectively, and

$$
  (∀ z ∈ L,\ ψ(β(z,Dy)) = 1) \quad ⇔ \quad y ∈ L + \ker D.
$$

For every injective linear coordinate map $C$ from a finite coordinate
space onto the Lie centralizer, every additive Haar measure $db$ there
and every complex weight, put $q=dY(L)/db(C^{-1}L)$ using real volumes
cast to the complex numbers. Then $q$ is nonzero. There is an orbital
term at $x$ with the prescribed weight and `FrameMass` for $e,C,db,q$.
Its unweighted integral is a `QuotientOrbital` and satisfies
`WhittakerLattices` in the indicated dimension for `evenWhittaker` or
`unitaryWhittaker` at the same $ψ,c$. In particular the lattice in the
polar identity is exactly the one used in the volume ratio.
