# Field extension invariance of the cameral defect

`cameralDeltaExtensionInvariant` proves `CameralDeltaExtensionInvariantStatement`.
For a geometric point of the generically regular open, extending its
algebraically closed field preserves the value of `cameralDelta`.

Ngô gives the normalization formula for $\delta_a$ in Corollaire 4.9.4
(p. 70) of *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), and uses $\delta(a)$ as a function at the start of
§5.6 (p. 100). Field extension invariance is implicit in this interpretation.
The proof concerns the split cameral version of the formula defined in
`Langlands.Ngo.Hitchin.Delta`. It requires neither a marking nor projectivity.

## Proof

Write $U$ for `regularBase X rs a`, $X_U=U\times_B X$ and
$\widetilde X_U$ for the cameral cover of $X_U$ attached to
`regularParameter X rs a`. The structure morphism of
`splitCameralFamily X rs a π P` factors as
\[
  \widetilde X_U\times_X P \longrightarrow X_U \longrightarrow U.
\]
The first map is finite by `splitCameral_finite`, since the cameral map
$\pi$ and $P\to X$ are finite and finiteness is stable under base change
and composition. The second map is the pullback of $X\to B$ along
$U\to B$, so it is smooth and quasi-compact. Thus the composite is
locally of finite type and quasi-compact. Writing the second map as
`Limits.pullback.fst` lets Lean infer both properties of the composite.

The equivalence `SemidirectProduct.equivProd` identifies the underlying
set of $W\rtimes_\varphi D$ with $W\times D$, proving finiteness. Apply
`fibrewiseDefectExtensionInvariant` to the composite with the action
`splitCameralFamilyAction X rs a ρ π hπ P F` and the given lattice action
$\kappa$. By the definitions of `cameralDelta` and `DeltaExtensionInvariant`,
the resulting equality for every geometric point and field extension is
exactly the assertion.
