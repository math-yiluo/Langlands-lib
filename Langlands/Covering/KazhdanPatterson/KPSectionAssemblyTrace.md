# Operator traces for assembled tests

Fix the Haar measure $\alpha$ on the positive split parameter group. `KPSectionOperatorTraces` specifies values $a,b$ of the integrated right actions for the linear and covering tensors after split averaging with trivial character. It requires right invariant Haar measures on the norm-one group and on the quotient of the cover by its split centre. The measure on the cover quotient must push forward to the linear measure. The choice of these measures and their Borel structures is existential.

The lemmas in `KPSectionAuxiliaries.Assembled` apply when the distinguished pair satisfies the local test conditions and the auxiliary cuspidal place differs from the distinguished place. `tensorTrace` uses the finite support controls, the restricted tensor factors and the complex orbital identities on all split translates. With the two operator traces this gives the joint expansion in `KPSectionTensorTrace`.

* `compare` assumes finite matching also at the distinguished place. All other finite tests match by construction, so summing the matched power classes gives $a = (n\,\mathrm{kpSectionSplitScale}(n,\alpha)) b$ at every power index.
* `extract` assumes this equality for the initial index and isolation of the rational matrix $x$ whose $n$th power is regular elliptic. It chooses geometric measures for $x$, uses detection at every other finite place and the prescribed complex factors to calibrate the linear orbital integral, and applies `kpSectionTensorTrace_extract`. This gives a nonzero regular invariant orbital measure with matching at $x$ in the distinguished completion, in twisted cover coordinates.

These deductions specialize the geometric trace comparison to the assembled tests. Existence of the two operator traces is a hypothesis in each deduction.
