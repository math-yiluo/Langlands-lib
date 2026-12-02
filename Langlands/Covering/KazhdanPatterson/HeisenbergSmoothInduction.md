# Smooth induction from a Lagrangian subgroup

Let \(N\) be a Hausdorff nonarchimedean group of Heisenberg type with central
coefficient subgroup \(A\), let \(L\) be Lagrangian, and let
\(\theta:L\to\mathbf C^\times\) be continuous and injective on \(A\).
`IsHeisenbergType.isOpen_lagrangian` uses that \(L\) is its own centralizer,
hence closed, and has finite index. The kernel of \(\theta\) is open in
\(L\) by `isOpen_ker_of_continuous_complex_character`, so its image is open
in \(N\).

`lagrangianDelta` is the coinduced function supported on \(L\) and equal to
\(\theta\) there. It takes value \(1\) at the identity and is fixed under
right translation by the kernel just described. Thus the smooth vectors
form a nonzero subrepresentation of the irreducible algebraic coinduction
from `HeisenbergStoneVonNeumann`. They exhaust that coinduction, giving
`smoothInducedLagrangianEquiv` and `isIrreducible_smoothInduced_lagrangian`.
The finite index of \(L\) gives finite dimensionality, and the coinduced
action of the centre is scalar through the restriction of \(\theta\).

For any irreducible representation with this scalar action,
`rank_intertwiningMap_smoothInduced` uses the Stone–von Neumann isomorphism
to identify its maps to the induction with endomorphisms of the induction.
Schur's lemma over \(\mathbf C\) makes this endomorphism space a line.
This expresses the smooth version of the induction and uniqueness
argument of Kazhdan and Patterson, *Metaplectic forms* (1984), §0.3,
printed pp. 54–55.

The group-theoretic lemma `pow_mem_center_of_commutator_mem` also records
that if commutators lie in a central subgroup killed by \(n\), then
conjugation by an \(n\)-th power is trivial. The proof multiplies the same
central commutator at each step of the power.
