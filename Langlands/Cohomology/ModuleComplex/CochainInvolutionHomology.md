# Cohomology of a cochain involution summand

Let \(R\) be a commutative ring, and let \(K\) and \(L\) be cochain
complexes of \(R\)-modules indexed by the nonnegative integers.

- `homologyMap_smul_eq`: the cohomology map of \(r\cdot a\) is \(r\) times
  the cohomology map of \(a\), for a cochain map \(a\colon K\to L\) and
  \(r\in R\). The proof uses that cycles inject into cochains and that
  cohomology is a quotient of cycles.
- For cochain maps \(i\colon L\to K\) and \(p\colon K\to L\) with
  \(p\circ i=1\), the cohomology map of \(i\) is injective
  (`injective_homologyMap_of_retract`). A cohomology class \(x\) of \(K\) is in
  its image exactly when the cohomology map of \(i\circ p\) fixes \(x\)
  (`mem_range_homologyMap_retract`).
- A cochain involution \(\sigma\) of \(K\) induces an involution on each
  cohomology module (`homologyInvolution_involutive`).

Fix \(s,c\in R\) with \(s^2=1\) and \(2c=1\). The module
`CochainInvolutionSummand` constructs the subcomplex
`involutionCochain σ s` of cochains \(x\) with \(\sigma x=sx\), its
inclusion into \(K\) and the projection \(x\mapsto c(x+s\sigma x)\) onto it.
`involutionCochainHomologyEquiv σ hσ s c hs hc n` is the linear equivalence
from the degree-\(n\) cohomology of this subcomplex to the submodule of
classes \(z\) of \(H^n(K)\) with \(\sigma z=sz\). It is the cohomology map of
the inclusion (`involutionCochainHomologyEquiv_val`).

## Proof

The inclusion is split by the projection, so its cohomology map is
injective. The composite of the two cochain maps on \(K\) is
\(c(1+s\sigma)\). Because cohomology maps are additive and \(R\)-linear in
the cochain map, it induces \(c(1+s\sigma)\) on \(H^n(K)\). This is the
projector onto the \(s\)-eigensubmodule of the induced involution, so the
image of the inclusion, which is the fixed submodule of that projector, is
the eigensubmodule.
