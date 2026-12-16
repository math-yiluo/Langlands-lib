# A positive contribution on the matching ordinary fibre

`kpDiscreteWordDetection` proves `KPDiscreteWordDetectionStatement`.

For each test take the inclusion of the ordinary trace and determinant fibre. Apply `kpSignedPacketMoment` to this inclusion and the given cover injection. Assign the cover weights on the left of the disjoint union and the negatives of the ordinary weights on the right. `KPDiscreteHeckeMoment.hasSum` gives total zero. Summability restricts along each injection into the disjoint union, so splitting the sum gives the first conclusion, including when the ordinary fibre is empty.

`KPManifoldTraceFactor.positive` computes the real part of a square trace in a Hilbert basis as the sum of squared column norms using `operatorTraceBasis`. Irreducibility supplies a nontrivial space and hence a basis vector. Some test acts nontrivially on this vector. Otherwise its continuous orbit map would integrate to zero against all real smooth compactly supported functions. It would vanish almost everywhere and then everywhere by continuity and the Haar measure, contradicting its value at the identity. Thus all real parts are nonnegative and some test gives a strictly positive one.

Take a cover index with positive coefficient and choose the test just found for its representation. Taking real parts of the sum in the first conclusion gives a nonnegative series with a positive term. Its sum is strictly positive.
