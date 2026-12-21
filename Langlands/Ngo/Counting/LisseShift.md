# From lisse factors to perverse semisimplification

Let $X$ be smooth separated of relative dimension $d$ and of finite type over a finite field $k$ with $\ell$ invertible. The arithmetic comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.8.2–6 motivates identifying the perverse semisimplification on a smooth open with a shift of a monodromy model.

## The exact functor

`lisseShift` puts an arithmetic lisse sheaf $A$ in ordinary degree $-d$, using the [perversity of the resulting single complex](PerverseLisse.md). It is additive. Its cohomology recovers the associated condensed module in degree $-d$ by `ordinaryShiftedIso` and vanishes in all other degrees. Thus `lisse_shiftedAdic` gives lisse cohomology on a Noetherian base.

`shortExact_lisseShift` takes a sequence of lisse sheaves that is short exact in the adic category to a short exact sequence in the middle heart. Pass through the equivalence with condensed modules and form single complexes in degree $-d$. Lift the connecting map of their distinguished triangle to bounded constructible complexes using the inclusion's comparison with shift. The [triangle characterization of exactness](../../Geometry/Perverse/GenericRankProof.md) gives the result.

## The affine irreducible case

Suppose $X$ is also affine and irreducible. By [simplicity for lisse cohomology](SimpleLisse.md), `simple_lisseShift` takes an irreducible adic local system to a simple perverse sheaf. The exact functor and its preservation of splittings now give `LisseFactors.semisimplification` by induction on the [lisse factor relation](LisseFactors.md).

Assume monodromy is an equivalence at the chosen geometric point. For $K\simeq A[d]$ and a [perverse model](PerverseLisse.md) $S$ of the semisimplified arithmetic monodromy of $A$, `semisimplification_of_shiftedModel` proves `Semisimplification K S` in the sense of [splitting finite extensions in the heart](Semisimplification.md). Indeed, split a filtration of $A$, obtaining $B$. Its monodromy is a semisimple model, so uniqueness gives an isomorphism between $B$ and the lisse sheaf used to realize $S$. Transport the preceding semisimplification along the shifted isomorphism and the given realization of $K$.

If $K$ in the middle heart has lisse cohomology, `semisimplification_of_lisseModel` takes $A$ to be the local system associated to $H^{-d}K$ and uses the isomorphism recovering $K$ from this sheaf.
