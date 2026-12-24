# Height bounds on the local epsilon correction

For a nonarchimedean place Arthur, *A stable trace formula III*, §4,
proof of Lemma 4.3, pp. 56–58, reduces rapid decrease to tempered
elliptic characters. We use the unnumbered formula on p. 57
$$
 \varepsilon_M(f)={}^c\varepsilon_M(f)
  -({}^c\theta_M^E(f)-{}^c\theta_M(f)).
$$
The domain in this module is `Epsilon.tests00`, the compact test
classes vanishing locally at the specified exceptional classes.
The regular orbital values of the correction are **endoscopic minus
ordinary** weighted orbital values, as in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.4.4(1),
p. 975. The comparison map in `Epsilon.Realizes` is **ordinary minus
endoscopic** compact theta. This agrees with Arthur and with the link
calculation in `Local.WeightedDifference`. The display following
VIII.4.4(5), p. 977, prints the opposite theta difference. The decay
argument uses closure under subtraction and works in either order.

`schwartz_epsilon` extracts the compact remainder from `Realizes`.
It belongs to `heightClasses` because of its finite height support.
Subtraction and addition in that submodule give the Schwartz estimate
of VIII.4.4(6), p. 978, for the given family of functionals.
`schwartz_representatives` uses the linear representatives in the same
realization. Evaluation on a height slice of a representative, followed
by projection to the compact quotient, computes the corresponding
coefficient of the class. This gives `IsSchwartz` for the pulled-back
functionals, together with the prescribed regular values and compact
open bi-invariance for each representative.

`schwartz_epsilon_of_assembly` provides the two input estimates.
For the ordinary term it uses `compactTheta_height` with identity
projection, assuming an identification with the compact recursion
and the weighted Fourier hypothesis at each node. The imaginary
torus has Haar probability and the coefficient at $x$ uses the
negative phase, as in `HeightDerivative`. This gives the decay part
of VIII.1.8(1), p. 952. For the other term it uses
`schwartz_of_auxiliary` and the transfer sum of VIII.3.6(1), p. 965,
on the slices as on p. 966. This requires a decomposition of the
functionals, the transfer equation, agreement on common heights,
vanishing outside the auxiliary lattices and estimates for the
auxiliary classes.

`epsilonFibre` takes the class of `Epsilon.epsilon` itself as the
exceptional factor of `OrbitalFibre`. Given the Schwartz estimate and
geometric cuspidality, `rapid_epsilonFibre` applies `rapid_mod_induced`.
The height factorization and local constancy come from `Parameters`.
The tested functional may lie in the span of the selected family
modulo the annihilator of the common induced kernel. Membership in
that sum for a given unitary character is a separate input. The result
is the norm estimate used in `OrbitalFibre.density`.
