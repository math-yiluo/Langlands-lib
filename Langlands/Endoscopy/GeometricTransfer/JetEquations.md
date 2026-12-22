# Local elliptic equations in the continuous dual

This module makes the continuous-dual step in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.5.7,
pp. 134–135, and I.5.9, pp. 138–140, conditional on the local test
space results used there. The closed coefficient model comes from the
formal series descriptions in I.5.2 and I.5.6. The argument uses the
interpolation result of `JetDual`.

## Local forms on global coordinates

A `JetModel` for a global test space $X$ consists of a surjective linear
localization $p:X\to X_0$ and a continuous linear closed embedding of
$X_0$ into a product of copies of $\mathbb C$. Its `forms` are the
functionals $f\circ p$ with $f$ continuous on $X_0$. Surjectivity of
$p$ makes `lift` injective. For the quotient by the closed germ kernel
of an `ArchOrbital` with a given closed coefficient chart, `mem_jetForms`
identifies these forms with the underlying linear maps of the supported
continuous distributions by `supportedEquiv`.

For a global linear map $T:X\to Y$ and two such models $P,Q$, suppose
that a continuous local map $L:X_0\to Y_0$ satisfies $qT=Lp$.
`pull_map` commutes the two pullbacks. When $L$ is injective, `map_forms`
then gives $T^*(Q.\mathrm{forms})=P.\mathrm{forms}$ by surjectivity on
the continuous dual. Also `supported_kernel` gives

$$
  \ker T^*\cap Q.\mathrm{forms}
    = q^*(\operatorname{ann}(\operatorname{range}L)),
$$

since vanishing on $T(X)$ is equivalent, by surjectivity of $p$, to
vanishing on $L(X_0)$. If the latter range is the intersection of the
kernels of continuous local equations that commute with localization,
`kernel_equations` applies `JetDual.ann_equations` and commutes pullbacks
once more. This gives the algebraic sum of the transposes of the global
equations applied to the local forms of their respective targets.

## The three relation spaces

For a simultaneous transfer `Diagram`, `equationModel` assigns the
auxiliary local model to each irrelevant Levi and the same stable local
model to every occurrence of a given pair. For a covered diagram with
finite automorphism groups, `jet_local_image` obtains the local image
equality from the global projected image and the lifting of local
solutions to that projected space. The forward inclusion uses
`projected_iff_equations`, and in the reverse direction one lifts a
solution and takes a global preimage.

`jet_kernel` uses the local image equality and the commuting squares,
then rewrites the sum of transposed equations by `relations_eq_iSup`.
The result is the sum for irrelevant Levis, residuals under the pair
automorphisms, and differences of two inductions of a common averaged
form. The indexing retains distinct embeddings even in one elliptic
datum. The local image, the descent of the equations, and the closed
charts must be supplied in an application. `jet_kernel` uses fixed
measure coordinates.
