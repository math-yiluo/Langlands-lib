# Existence of the canonical extension of `Γ` by `u`

The module `Langlands.Endoscopy.Rigid.CanonicalExtensionExistence` proves
`CanonicalExtensionExistenceStatement` of `Langlands.Endoscopy.Rigid.GerbeStatement`:

```lean
theorem canonicalExtensionExistence : CanonicalExtensionExistenceStatement.{u}
```

For a field `F` with separable closure `K` and a local invariant map `inv` satisfying
`IsLocalInvariant F K inv`, there is an extension `W` of `Γ = Gal(K/F)` by the profinite group
`u(K)` with `W.IsCanonical inv`. This is the existence part of T. Kaletha, *Rigid inner forms of
real and p-adic groups*, Ann. of Math. 184 (2016), §3.2 (source id
`kaletha-rigid-inner-forms-2016`). Kaletha deduces it from Theorem 3.1 and
Neukirch–Schmidt–Wingberg 2.7.7.

## Proof

The theorem combines two results:

- `canonicalExtensionExistence_of_levelSecond`
  (`Langlands.Endoscopy.Rigid.CanonicalExtension.Reduction`) derives the statement from
  `LevelSecondCohomologyStatement`, the levelwise computation of `H²(Γ, u_{E/F,n})` in the proof of
  Kaletha's Theorem 3.1.
- `levelSecondCohomology` (`Langlands.Endoscopy.Rigid.LevelSecondCohomology`) proves
  `LevelSecondCohomologyStatement`.
