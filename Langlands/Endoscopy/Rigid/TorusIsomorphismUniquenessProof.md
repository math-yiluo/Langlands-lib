# `Langlands.Endoscopy.Rigid.TorusIsomorphismUniquenessProof`

Proof of `TorusIsomorphismUniquenessStatement` (`Langlands.Endoscopy.Rigid.TateNakayamaStatement`):
for a separable closure `K` of a field `F` with a local invariant `inv`, a canonical extension
`W`, and two families `ι`, `ι'` of maps `Ȳ_{+,tor}(Z → S) → H¹(u → W, Z → S)` with the
properties of `IsKalethaTorusFamily`, `ι = ι'` on every valid object `[Z → S]` (T. Kaletha,
*Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §4.2, uniqueness part
of Theorem 4.8).

## Theorem

- `torusIsomorphismUniquenessStatement : TorusIsomorphismUniquenessStatement`.

## Proof

The route differs from Kaletha's, who reduces to anisotropic tori and uses that a
homomorphism from a divisible group to a finite group vanishes. Here the reduction
`TorusFamily.eq_of_restrict_eq_of_division` (`Langlands.Endoscopy.Rigid.TorusUniquenessAlgebra`)
is applied with:

- `restrictCocycle_eq_of_isKalethaTorusFamily`
  (`Langlands.Endoscopy.Rigid.TorusRestrictionUnique`): representatives of `ι(y)` and `ι'(y)`
  have the same restriction to `u`;
- `exists_division` (`Langlands.Endoscopy.Rigid.TorusKernelDivision`): for every `N > 0` the
  object `[ker(q ≫ [N]) → S]` with quotient map `q ≫ [N]` is valid and receives a morphism
  from `[Z → S]` over the identity of `S`;
- `exponent_ybarPlusTor_pos` (`Langlands.Endoscopy.Rigid.TorusUniquenessAlgebra`): the exponent
  of `Ȳ_{+,tor}` is positive.

The instances needed by these lemmas come from the hypotheses: `K` is separably closed
(`IsSepClosure.sep_closed`), `F` has characteristic `0` (`IsLocalInvariant.charZero`), hence so
has `K`, and a separably closed field of characteristic `0` is algebraically closed. The
hypothesis that `W` is canonical is not used.
