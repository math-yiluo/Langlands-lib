# Whittaker equations for a regular Arthur entry

`Langlands.Endoscopy.Tempered.ArthurCellStatement` gives `CellEquations`
for the lift \(w\) with the common-Levi entry specified by
`ArthurSection.Regular`. The operator applies this entry, left translation
by the representative and the scalar \(\epsilon_0(1/2)/\lambda\). For each
nonzero functional in the given inducing subspace \(L\), the two Jacquet
values in the conclusion use that same functional on one common cell.

The group is locally compact, nonarchimedean and second countable. The Levi
and parabolic are closed. The inducing representation and its inflation
are smooth. The half-point epsilon value at zero is nonzero. `ArthurCell`
requires an open cell with closed domain and an open character kernel
there. The long element and the lift representative lie in the compact
open subgroup of the Arthur section.

For each inducing functional the hypotheses supply the following data.

* A line of exponential twists through the specified representation carries
  two Jacquet continuations, one for the source and one for the target.
  Both use the given cell, character, compact subgroup and inducing functional.
* The unnormalized common-Levi entry \(J\) is meromorphic in the compact
  picture. On an accumulating subset of the convergence region it realizes
  the quotient integral with the section's measure. On that same subset
  the meromorphic quotient \(\gamma_A(0)/\epsilon_A(1/2)\) of the line
  factors equals the section's factor. The half-point epsilon function is
  analytic at parameter zero with the specified value there.
* A signed permutation has a list of inversions without repetitions,
  a transported system of pairs, and a decomposition of the Arthur line
  over that list. Its Weyl factor is \(\lambda\). At parameters accumulating
  at a point of the Jacquet continuation domain, `PinnedSteps` holds for
  the translated unnormalized entry, with scalar one. These parameters
  can differ from those used for the quotient integral.

This is an internal deduction for the nonarchimedean comparison in
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, §1.7, pp. 24–25, Theorem 1.8.1(1), p. 27, and the factorization
on p. 151. It concerns the unpaired operator used in §D.2, pp. 181–182.
The hypotheses do not require the Whittaker equation at zero or a separate
holomorphic normalized family. Construction of the pinned data and the
comparison of the inducing extension are separate steps.
