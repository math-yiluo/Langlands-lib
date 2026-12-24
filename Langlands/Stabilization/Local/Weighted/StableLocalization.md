# Stable support and clopen localization

In the proof of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, III.7.6(ii), p. 406, one first fixes the stable semisimple
class under the support of a stable distribution on the Levi. One then
translates that distribution by a split central element. These definitions
isolate the support data needed to justify the first step on `SourceSpace`.

For a `StableSource` on $M$, `stableSourceOver` is the intersection of
`sourceOver M O` with the annihilator of the kernel of stable regular orbital
evaluation. Thus it imposes finite rational orbit support above the indicated
semisimple set as well as stability.

`StableClassParameter` uses a continuous, rationally invariant parameter on
the twisted points with values in a zero-dimensional Hausdorff space. The
Jordan condition gives a semisimple part and constancy on removal of the
commuting unipotent part. On semisimple points, equality of parameters must
be equivalent to geometric conjugacy. The set `fibre c` of semisimple points
with value $c$ is therefore a stable class whenever nonempty.

`localize` is the transpose of multiplication on invariant tests by the
pullback of a clopen indicator from the parameter space. It uses the clopen
projection of `GeometricTransfer.sourceTests`.
