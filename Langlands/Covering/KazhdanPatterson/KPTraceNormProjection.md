# Projecting the KP quotient measure

`kpTraceNormProjection` projects the covering group to the linear adelic
group and divides out the positive real scalar determined by the determinant
norm. For positive rank, `kpTraceNormProjection_val` shows that the ordinary
projection is unchanged wherever it already lands in the norm-one subgroup.

`exists_kpTraceQuotientProjection` descends this map to a continuous map
from the KP automorphic quotient to the rational quotient of the linear
norm-one subgroup. It assumes the local covering projections are local
homeomorphisms, almost all lifted levels are open, and the rational lift
projects to the rational embedding. Every finite nonzero right invariant
measure on the source pushes forward to a positive real multiple of the
specified Haar quotient measure.

The split central lift maps to one and the lifted rational points map to
rational points by the norm-one calculation. This gives descent. Surjectivity
before descent follows by lifting norm-one elements. Right translations by
such lifts prove right invariance of the pushforward, which is nonzero by
its mass on the whole space. The uniqueness theorem for right invariant
regular measures on a quotient applies with counting measure on the
discrete rational subgroup. This argument transfers integral estimates from
the linear quotient without requiring a particular normalization on the cover.
