# Connecting sections on a finite scheme

`FrameWeil.constant_of_fibreFamilies` is an algebraic step in the study of
spaces of frames. Let \(D\) be a finite algebra over an algebraically closed
field \(k\), and \(B\) a formally smooth \(D\)-algebra. Assume that in each
closed fibre the restrictions of any two sections of \(\operatorname{Spec} B\)
over \(\operatorname{Spec} D\) occur in a connected affine family
(`FibreFamilies`). Then any function on sections constant on connected
affine families of sections (`ConstantInFamilies`) is constant.

The proof has three steps.

1. Two sections with the same reduction are joined over \(k[X]\) by
   `interpolate` and the map \(D[X]\to D\otimes_k k[X]\) taking the variable
   to \(1\otimes X\).
2. The reduction of \(D\) is a finite product of copies of \(k\), indexed
   by its maximal ideals. After tensoring with a parameter algebra \(R\),
   the quotient map to the product of copies of \(R\) remains surjective.
   Its kernel is the extension of the original nilpotent kernel, hence is
   nilpotent. Formal smoothness lifts any family on these reduced branches
   to a family of sections over \(R\). Specialization commutes with the
   quotient map.
3. Induct on the finite set of branches where the sections can differ.
   Vary the restriction at one branch by `FibreFamilies`, keeping all other
   restrictions fixed. Lift the resulting family by step 2. Its first
   endpoint has the same reduction as the first section, so step 1 applies.
   Its second endpoint agrees with the target on one more branch. Apply
   the induction hypothesis to this endpoint.
