# Smoothing from compact averages

Let `σ` be a strongly continuous isometric action of a second countable locally compact Hausdorff group `G` on a complex Hilbert space `H`. Let `j` be a continuous map from a compact second countable Hausdorff space `X` into `G`, and `ν` a Borel probability measure on `X`. A motivating case is the inclusion of a compact subgroup with its Haar probability measure.

`HasHilbertSchmidtAverages ν j σ` asks for a continuous complex-linear family of operators `A` indexed by continuous functions `f` on `X`. Each `A f` must be Hilbert–Schmidt and act on a vector `w` by integrating `f(k) σ(j(k)) w` against `ν`. The definition makes sense more generally whenever the displayed continuous maps and integrals are defined.

`HasHilbertSchmidtAverages.integrated` implies that every continuous compactly supported test `g` on `G` gives a Hilbert–Schmidt integrated action with respect to left Haar measure. This criterion is derived for smoothing on an inducing space. The proof sets `d(y)(k) = g(j(k)y)`. The map `d` is continuous for the uniform norm and vanishes outside the compact product `(range j)⁻¹ · tsupport g`. Fubini and left invariance give the integrated action on `w` as the integral of `A(d(y)) σ(y) w`.

The general estimate `isHilbertSchmidt_integral_comp_isometry` only needs strong integrability on each vector, integrability of the Banach space parameter `d`, and a continuous linear family `A` with Hilbert–Schmidt values. For the integral operator `T`, choose a Hilbert basis `b` and a finite index set `s`. Write `S` for the sum of `‖T* bᵢ‖²` over `s`. Pairing `T(T* bᵢ)` with `bᵢ` gives a sum of integrals. Cauchy–Schwarz in the finite sum, the isometry property and `hilbertSchmidt_adjoint_uniform` give

$$ S \le \sqrt{S} \int C \|d(y)\|\,d\mu(y). $$

Thus `S` is bounded uniformly in `s`. The adjoint is Hilbert–Schmidt, hence so is `T`.
