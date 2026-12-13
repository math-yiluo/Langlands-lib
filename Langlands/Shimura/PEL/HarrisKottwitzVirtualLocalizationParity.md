# A common scalar for local quadratic tensor norms

Let \(L/F\) be a quadratic extension of number fields. Let \(x_v\in F_v^\times\)
be one outside a finite set \(S\) of places. If the number of places in \(S\)
where \(x_v\) fails to be a norm from \((F_v\otimes_F L)^\times\) is even,
`exists_scalar_tensorNorm_of_even` gives a single \(d\in F^\times\) such
that \(d x_v\) is such a norm at **every** place. This includes the
archimedean places and uses the determinant norm even at split places.

`injectPlace` inserts a local unit into the idèles with one elsewhere,
using `Global.Place` and its actual completion. `projectPlace` extracts
the coordinate. `project_inject_place` and `project_inject_other` show
that multiplying the one-place idèles for \(v\in S\) gives precisely the
family \(x\).

`quadratic_place_kernel` identifies the kernel of the quadratic Artin
symbol on a one-place idèle. At a finite place,
`Artin.arithmeticFiniteArtin_finiteClassInclusion_eq_one_iff` from
`Langlands.ClassFieldTheory.Global.Artin.FiniteArtinUnramified` gives
exactly the range of the norm on \((F_v\otimes_F L)^\times\).
`Artin.arithmeticFiniteArtin_apply` and
`Artin.nyllIdeleClassEquiv_symm_finiteClassInclusion` identify the symbol
on `finiteClassInclusion F v x` with `quadraticIdeleNormObstruction`
on the idèle supported at \(v\). Both use the inverse of the geometric
norm-residue symbol. At an infinite place the proof removes this inverse
in the equality to one and applies the one-place idèle class norm
criterion.

The resulting sign on the product is \((-1)^m\), where
\(m\) counts the failures. Evenness gives trivial Artin symbol, so
`quadraticIdeleNormObstruction_eq_one_iff` expresses \(x\) as a principal
idèle times a norm. Take for \(d\) the inverse of the principal factor's
generator and project the relative idèle norm at each place.

This is a derived arithmetic step for the localization argument in
R. Kottwitz, *Points on some Shimura varieties over finite fields*, JAMS
5 (1992), proof of Lemma 18.1, printed pp. 439–440, especially the passage
from the trivial product to a global difference on p. 440.
The scalar here serves the norm hypothesis of `prescribedTensorNormClasses`
when the base is \(\mathbb Q\) and the quadratic extension is the Harris
imaginary quadratic field. The parity criterion above follows from the
Library's Artin kernel and idèle norm results.

Source `kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
