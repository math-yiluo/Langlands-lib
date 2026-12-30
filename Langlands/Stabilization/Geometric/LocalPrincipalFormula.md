# The principal stable formula on the unstable test space

Arthur, *A stable trace formula III*, §3, defines the unstable part of
the parabolic null space on p. 28 and uses it for Proposition 3.1(b),
(3.2), p. 29. It is essential to the removal of the lower terms on
p. 37 and to the principal case of (3.9) on p. 39.

`SourceCentre.stableImage` takes a compact test with central character
to its almost compact stable orbital class. The regular evaluations
detect zero in this quotient, so `mem_unsZeroTests` gives the submodule
identity `unsZeroTests_eq`. The unstable domain is the intersection of
`zeroTests T` with the kernel of this one map. By `unsZeroTests_basis`,
the second condition is equivalent to vanishing on any basis of the
stable geometric distributions with this character. Indeed their
extensions separate classes and act on compact representatives by
evaluation.

`StableCompactModification.precomp` carries the decomposition, lower
vanishing and factorization laws along a linear map of test spaces.
`principal_formula` starts with a modification on **all** central
compact tests. Its regular row must compute the stable weighted integral
on the corresponding height slice, and its stable image map must factor
linearly through `stableImage`. After restriction by the inclusion of
the unstable domain, the kernel identity forces this image to vanish.
This supplies the stable vanishing input of `principal_construction`
for the restricted modification.

The other hypotheses are those of the local construction, including
prior stability and germ developments, the limit condition and principal
expansions with descent or central alternatives, the surjection of
central lifts and a translating compact row on the restricted domain.
The height section is selected internally. The descent family `D`
specifies the cuspidality tests and should range over all proper Levi
subgroups when imposing full cuspidality.

The resulting `Realizes` assertion gives the compact representative and
its equality after adding the restricted correction as in (3.9), as well
as the regular and singular identities. `Realizes.descend` factors the
stable height sum `principalValue` through the projection of geometric
arguments to the prescribed character. This determines a unique bilinear
form `W` by surjectivity onto that image. `Realizes.character_value`
identifies evaluation of the cuspidal map with `W` on every such argument,
which also determines the map uniquely by separation. This gives (3.2)
on any full stable basis in the local model.
