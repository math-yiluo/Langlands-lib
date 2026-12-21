# From a transverse parameter to a whole wall

The specialization in `ArchimedeanWallSmooth` is one-dimensional. This
module derives a criterion for extending it across the entire fiber of a
coordinate $\pi:E\to\mathbb C$ in a parameter space $E$. It is motivated by
the single-wall factors in AGIKMS, arXiv:2410.13504v3, Appendix A.6 p. 151.
The geometric dependence on the chosen coordinate is an explicit hypothesis.

## Dependence and lifting

Suppose $J(t)$ acts between smooth induced spaces at exponents $r(t),s(t)$
and $A(z)$ between those at $p(z),q(z)$, with the same respective inducing
representations. `Along π l J A` means that eventually for $z$ in the filter
$l$, **every** $t$ with $\pi(t)=z$ gives the same operator as $A(z)$ after
transport to any common pair of flat pictures. `Along.of_picture` reduces
this check to one pair of pictures.

Fix $a\in\mathbb C$ and a nontrivial filter approaching $a$ through other
points. `HasLifts` requires, for each $t$ above $a$, a curve $u(z)$ with
$\pi(u(z))=z$ eventually and with both exponents converging to the exponents
at $t$ along the filter. For a continuous linear coordinate with $\pi(v)=1$
and continuous exponent maps, `hasLifts_linear` uses $u(z)=t+(z-a)v$.

## Extension and consequences

Given `SpecialValue A c a S`, assume the maps $c(z)A(z)$ are isometries
for the Hilbert norms eventually on the approach filter.
`isometry_on_approach` derives this bound from the original product and
pairing identities and their scalar comparisons. If `HasLifts` holds and
`Along` holds for $J,A$ on the punctured neighborhood of $a$,
`SpecialValue.extend` gives a family $T$ of smooth intertwiners. It equals
$c(\pi(t))J(t)$ off the central fiber. The equality of pictures for $T$ and
the regularized line family `normalized A c a S` holds on a neighborhood
including $a$.

The proof uses the isometric identification of the Hilbert spaces at different
exponents, which carries embedded sections to their flat transports.
`SpecialValue.vary_picture` therefore transfers convergence for varying
inputs to any fixed pair of pictures. On a lift of $t$, apply this convergence
to the equality of pictures on the punctured neighborhood. The resulting
limit of the transported intertwiners is the transport of $S$ to the fibers
at $t$. The joint translation lemma in `ArchimedeanWallAction` makes this
limit equivariant, so it can be used on the central fiber.

`Along.analyticAt` gives analyticity of `pictureCoefficient` for **every**
smooth input and every Hilbert test at each point above $a$ where $\pi$ is
analytic. This follows by changing pictures in the line test and composing
with $\pi$. `Along.isometry` and `Along.continuous` give the norm identity
and smooth continuity on the central fiber, the latter for unitary inducing
representations. `Along.inverse` transports the two inverse identities for
opposite families by cancellation of flat transports.
