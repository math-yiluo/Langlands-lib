# Normalizing an orbit product on one rectangle

`IsOrbitRectangle j p s D A` means $p(s)\subseteq A$ and for each $x\in A$
there is a lift $y$ at which $\{k:j(k)y\in s\}=D$. The condition is stable
under direct products. For an injective homomorphism $j$ preserving the fibers
by left multiplication, the image of $D\times A$ using any local section on
$A$ has this property by cancellation.

For an invariant orbit section, `IsOrbitRectangle.product_mass` computes the
product measure of the inverse image of $s$ as $\kappa(D)\xi(A)$ whenever
$s,A$ are measurable, both measures are s-finite, $j$ is measurable and
$\kappa$ is right invariant. Each contributing slice in the measurable section
is a right translate of $D$. This argument works even if the original lifts
on $A$ were chosen without measurability.

`IsOrbitRectangle.orbitProduct` applies this computation when $p$ is continuous
with conull image and fibers the translates $j(K)y$, and right translations
induce measure-preserving transformations on the base. Under the stated
topological hypotheses, `exists_measurable_orbit_section` provides a measurable
section on the image. If $\kappa(D)\xi(A)=\mu(s)$ is finite and positive for
the bi-invariant s-finite group measure, the uniqueness argument in
`IsInvariantOrbitSection.orbitProduct` gives the full product formula.
