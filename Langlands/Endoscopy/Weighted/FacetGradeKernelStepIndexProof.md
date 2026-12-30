# Comparing the indices along an integral direction

`gradeKernelStepIndex` proves `GradeKernelStepIndexStatement` by realizing
the direction \(c\) as a rational cocharacter \(\nu\) in the apartment and
as a toral Lie vector \(Z\). It applies `Displacement.relIndex_eq` to
\(g\mapsto gZ-Z\). The fixer inclusion at the initial position \(v\) is a
hypothesis, and `Displacement.toral_detects` provides the kernel test.
The remaining argument constructs representatives of the additive cosets.

Let \(Y\) have strict depth zero at \(v'\). Project to the positive
\(\nu\)-weights to obtain \(U\). The projection is constructed by induction
over the sum of the rational weight spaces. In chart coordinates it retains
precisely the root entries with \(c(\alpha)>0\). Thus \(U\) still has
strict depth zero at \(v'\). On the other entries
\(v'(\alpha)-v(\alpha)=\delta c(\alpha)\le 0\), since \(\delta>0\),
and the toral bound is unchanged. Hence \(Y-U\) has strict depth zero at
\(v\).

The vector \(Z\) has weight zero. On every nonzero weight space of
positive weight \(i\), the map \(X\mapsto [X,Z]\) acts by \(-i\),
invertible by separation from zero. Splitting off the weight \(i\)
part modulo weights at least \(i+1\) verifies the differential condition
of `RationalLie.triangularOrbit` for the identity morphism and the full
Lie algebra. This gives a rational point \(g\) of the dynamic unipotent
subgroup with \(gZ=Z+U\).

To show that \(g\) belongs to the grade kernel at \(v'\), first observe
that every rational character sends \(g\) to the identity. In the
multiplicative group the image lies in both the dynamic unipotent subgroup
and the centralizer. This gives zero valuation height. For a weight vector
\(X\) of depth at least \(d\) at \(v'\), the unipotent expansion places
\(gX-X\) in strictly higher weights. Its coordinates of the original
weight vanish. By `strict_from_same_weight`, whenever \(gX\) has depth
at least \(s\), the difference has strict depth \(s\). If \(gX\) failed
the depth \(d\) bound, take its exact depth \(s<d\). Both \(X\) and
\(gX-X\) would then have strict depth \(s\), a contradiction. Applying
the argument at \(d\) and summing over weights gives the increase required
by `mem_of_increase`. Thus \(g\) represents the desired coset.
