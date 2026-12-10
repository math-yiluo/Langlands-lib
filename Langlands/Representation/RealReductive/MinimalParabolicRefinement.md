# Minimal refinements of a parabolic pair

`ParabolicPair.IsMinimalRefinement P S` means that \(S\) is minimal and its
split part and nilradical contain those of \(P\).
`exists_minimal_refinement` extends the given split part to a maximal
commuting subspace of the self-adjoint directions and chooses a regular
element in this extension. The new element is positive on each ambient
weight that was positive on the original regular element.

The joint weight decomposition of the ambient algebra identifies an
eigenspace for the original regular element with a sum of the joint weight
spaces having that eigenvalue. For positive eigenvalues each summand is
contracted by inverse conjugation by the exponential of the new regular
element. The original nilradical therefore lies in the contracting Lie
subspace of the new pair, which lies in its nilradical.

This is the refinement of a parabolic by a minimal parabolic used in
induction in stages. The split-space geometry is the restricted-root
description of parabolics in Knapp, *Representation Theory of Semisimple
Groups*, Chapter V, §5. Bernstein–Krötz use a minimal parabolic contained
in the given parabolic in their proof of Theorem 11.5.
