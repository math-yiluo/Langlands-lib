# The normalizing factor of the residue at an exceptional point

`IsKPExceptionalResidue` normalizes the continued Eisenstein series at an
exceptional quasicharacter \(\omega\) by
\[
  \Bigl(\prod_{i<j} \Lambda_{ij}\bigl(n(\nu_i-\nu_j)\bigr)\Bigr)^{-1},
\]
where \(\Lambda_{ij}\) is a completed L-function
(`HeckeCharacter.IsCompletedLFunction`) of the root character \(\chi_{ij}\) of
\(\omega\) (`IsKPRootPowerHeckeCharacter`). This module shows that this factor
is holomorphic at \(\nu = 0\) in the following sense: it agrees near \(0\) with
a function holomorphic at \(0\), at every \(\nu\) where each \(\Lambda_{ij}\)
is holomorphic at \(n(\nu_i-\nu_j)\). These are the points through which the
limit in `IsKPExceptionalResidue` is taken. This is the analytic input on the
L-functions for the residue of Kazhdan and Patterson (*Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), §II.1, p. 113).

## Results

Let \(\omega\) be exceptional (`IsKPAdelicExceptionalCharacter`) with real
exponent \(\lambda\) (`IsKPEisensteinExponent`).

- `IsKPAdelicExceptionalCharacter.exists_analyticAt_inv_completedLFunction`:
  for \(i<j\), \(1/\Lambda_{ij}\) agrees near \(0\) with a function holomorphic
  at \(0\), wherever \(\Lambda_{ij}\) is holomorphic. There are two cases.
  - Simple root, \(j = i+1\): \(\chi_{ij}\) is the idele norm
    (`IsKPAdelicExceptionalCharacter.rootCharacter_eq` in
    `KPExceptionalRootCharacters`). The claim is
    `HeckeCharacter.IsCompletedLFunction.exists_analyticAt_inv_eq_of_eq_norm`.
  - \(j \ge i+2\): \(|\chi_{ij}| = \|\cdot\|^{j-i}\)
    (`IsKPAdelicExceptionalCharacter.norm_rootCharacter`). By
    `HeckeEulerProduct.norm_finiteComponent_uniformizer_of_norm_onIdeles`, the
    exponent of \(\chi_{ij}\) is \(\beta = j-i \ge 2\). Then \(0\) lies in the
    half-plane \(1 < \beta + \operatorname{Re} s\), and the claim is
    `HeckeCharacter.IsCompletedLFunction.exists_analyticAt_inv_eq`.
- `IsKPAdelicExceptionalCharacter.exists_analyticAt_normalizingFactor`: there
  is \(C : \mathbb C^r \to \mathbb C\), holomorphic at \(0\), with
  \[
    C(\nu) = \Bigl(\prod_{i<j} \Lambda_{ij}\bigl(n(\nu_i-\nu_j)\bigr)\Bigr)^{-1}
  \]
  for all \(\nu\) near \(0\) at which every \(\Lambda_{ij}\) is holomorphic at
  \(n(\nu_i-\nu_j)\). The function is
  \(C(\nu) = \prod_{i<j} g_{ij}\bigl(n(\nu_i-\nu_j)\bigr)\), with \(g_{ij}\) from
  the previous result. Each factor is a holomorphic function composed with a
  linear form vanishing at \(0\).

The module does not show that \(C\) vanishes on the simple-root hyperplanes or
that it is nonzero elsewhere.
