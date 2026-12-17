# Lifting geometric Frobenius and detecting fixed points

`Langlands.Ngo.Counting.localFrobenius` proves `LocalFrobeniusStatement`. Surjectivity of the absolute residue homomorphism gives a lift. By `Galois.FiniteField.profiniteEquivalence_geometric`, the degree of every such lift is the image of one in the profinite integers.

`isFrobeniusLift_of_degree` applies to an open continuous degree homomorphism with kernel `I`. In the compact target, nonnegative powers of a topological generator are dense because their closure agrees with the closure of the integral powers. Pullback through the open map preserves density. The preimage of each power is the corresponding coset modulo `I`. The reductions of a profinite generator to finite cyclic groups have open kernel and yield the required locally constant maps by composition.

`IsFrobeniusLift.invariantAction` restricts the action and its inverse using normality. Each element has open stabilizer by local constancy and hence some positive power of the lift in its stabilizer by compactness. If an inertia invariant is fixed by the lift, its orbit map is constant on the dense union of cosets, hence everywhere. The inclusion into the original group detects equality, giving uniqueness of the induced automorphism.
