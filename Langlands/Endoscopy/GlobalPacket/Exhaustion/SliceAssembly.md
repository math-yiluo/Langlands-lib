# From transfer on slices to the discrete Hilbert sum

`SliceAssemblyStatement` combines the local transfer comparison with the
spectral decomposition in `GlobalAssemblyStatement`. The intended applications
are the symmetric Hecke module in Arthur, *The Endoscopic Classification of
Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and (1.5.3)–(1.5.5), and the
unitary formula in Mok, arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2 and
(2.5.1)–(2.5.8). The statement isolates an analytic implication in these
formulas. `AssemblyTheorems` lists the general results it assumes, including
`SliceTransferStatement`, `SliceMatchesStatement`, `GlobalAssemblyStatement`
and the results those statements take as hypotheses.

Fix a simple stage, an ordinary Levi model, invariant forms and level
expansions, an endoscopic system with comparison rows, and an occurrence
model for each linear parameter. Assume `AssemblyInputs` for these data,
coverage by levels and compatibility with the local involutions. The height
space is subsingleton. The permitted tests are the full locally symmetric
Hecke space of the stage.

`SlicePresentations` requires the following for each parameter.

* Local models admit completions preserving the indicated actions, fixed
  spaces and distributions. Along one family of test slices the completed
  factors realize the given actions of all restricted occurrences. There
  is a factorization of Haar measure and, outside the initial finite set,
  a unique unramified occurrence with trivial pairing at each finite place.
* On each slice, at the parameter's radius and transferred class, either
  `EllipticSlice` or `ProperSlice` holds. The former requires empty proper
  selection and normalized local transfers on the specified generators,
  with the weighted elliptic lift data. The latter requires an empty copy
  type and compares the two proper expansions through the component forms.
  Both concern the same ordinary Levi model and the same endoscopic rows.

The conclusion gives `OccurrenceModel.Matches` for every parameter and
`Assembled` for this very family. The latter includes `G.Decomposition`.
For every parameter and symmetric test, the traces of the sign-selected
copies and the multiplicity-weighted automorphic characters each sum to
the trace of the selected compression. A linear isometric equivalence maps
the whole discrete space onto the Hilbert sum over the parameters and
selected copies. Its inverse sends each parameter space onto the prescribed
closed fibre. The integrated action preserves the discrete space and the
equivalence intertwines this action coordinate by coordinate.

The statement does not produce the endoscopic transfer data, determine the
number of copies in an arbitrary model, or distinguish representatives of
an outer orbit. Applications must specify the localization, sign, copy
count and local actions together.
