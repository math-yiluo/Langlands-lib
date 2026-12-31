# Local cuspidality on real stable test quotients

Mœglin–Waldspurger, vol. 1, I.5.5 (2), p. 130, give the stable analogue
of I.5.2 (3), pp. 122–123. `RealStable.Chambers.CuspCharts.localized`
proves the comparison for a finite union of stable semisimple classes
under the geometric and analytic hypotheses below. The quotient is the
stable quotient on the auxiliary group. All subspaces in the equality
live in the global stable test quotient, before localization.

## Data and conclusion

`Classes.parameter` takes the stable semisimple parameter of the class
partition and pulls it back along the auxiliary projection. Its inverse
image of the chosen finite set is exactly the locus defining the joint
germ quotient, by compatibility with Jordan decomposition.

Given chamber presentations for the individual classes, `CuspCharts`
uses a system $R$ of proper restrictions with finite parameter sets on
the lower spaces mapping to the chosen set. Write $C$ for the common
kernel of those restrictions and $K$ for the kernel of the chamber
model's joint localization. Then

$$
C+K=\bigcap_j R_j^{-1}(K_j),
$$

where $K_j$ is the lower germ kernel over its specified parameters.
The system of restrictions, global realization of cuspidal elliptic
torus functions in $C$, and local chart hypotheses are inputs. The
latter include continuity of the restriction rows on each complete
stage, elliptic families with finite-dimensional base spaces, sector
extensions with the estimates of `ChamberJumps`, the torus patches of
`ChamberTorusImage` and inversion on the remaining directions from
lower rays. The result uses the specified system of restrictions and
does not assert existence or exhaustiveness of the geometric data.

## Proof

The forward inclusion follows by descent of the restrictions. For the
reverse inclusion, fix a test in the intersection. In each class, lower
ray inversion gives flatness outside the elliptic pieces. The wall
comparison gives a common Taylor expansion on each piece. The torus
patches produce smooth lifts, hence lifts of the equivariant polynomials
by a Weyl invariant cutoff. The chamber realization theorem on the
closed subspace cut out by restriction rows yields a global cuspidal
test with the prescribed germ at this class.

The stable partition and `GermPartition.sup_germKernel` combine these
individual conclusions. The same lower supports work throughout and
there is no choice of a representative class in the empty case.
