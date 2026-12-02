# The metaplectic tensor and ordered product in degree one

`OrderOneProductStatement` states the degree-one specialization
of the tensor product (4.8) and the normalized product of
Kaplan, Lapid and Zou, §5.2. It expresses the specialization
by isomorphisms of actual smooth representations.

## Inputs

The field \(F\) has instances `Field`, `ValuativeRel`,
`TopologicalSpace` and `IsNonarchimedeanLocalField`. The
quantifiers use separate field and representation-carrier
universes. Take a rank \(r\) and a block shape `B : BlockShape r`
with `hB : 0 < B.length`. Let `K s` be central cocycles on
\(\mathrm{GL}_s(F)\) with coefficients `rootsOfUnity 1 F`,
`H : Fˣ →* Fˣ →* rootsOfUnity 1 F`, and `c : ℤ`.
Use `G s := (K s).pointwiseMul (determinantTwist H c)`,
`D s : LocalSplitData (projection (G s))`, and a faithful
complex coefficient character `ε` of `rootsOfUnity 1 F`.
The proof that the covering degree is nonzero in \(F\) is the
usual \(1\ne0\), and the power condition on the coefficients
uses their subsingleton structure.

Supply a comparison `m : NormalizedTwoCocycle.MapData` from
the `blockLeviCocycle` of `B`, `K`, `H` and `c` to `G r`
along the block embedding and the identity on the coefficients.
For each block supply an irreducible genuine smooth
representation \(\pi_i\) of the cover of that block, with
topology from its `D`. Take a character \(\omega\) of the
centre of the ambient cover and a genuine smooth representation
\(\tau\) of the covered Levi satisfying
`IsGenuineMetaplecticTensorProduct` for `m`, \((\pi_i)_i\),
and \(\omega\). This last hypothesis gives an irreducible
\(\tau\) on which the ambient centre acts by \(\omega\), with a
nonzero map from the restricted block tensor on the
determinant-power subgroup.

## Comparisons

The fixed-family assertion `OrderOneProductComparison` uses
\(\pi_i^{\mathrm{lin}}\) obtained by `orderOneToLinear` on
each block. It asserts both of the following.

1. `orderOneLeviToLinear` of \(\tau\) is isomorphic to
   the ordinary tensor \(\bigotimes_i\pi_i^{\mathrm{lin}}\),
   given by `FiniteTensor.externalSmoothObject`.
2. `orderOneToLinear` of the `kpNormalizedInduction` of
   \(\tau\) is isomorphic to the ordinary normalized product
   of the \(\pi_i^{\mathrm{lin}}\), given by
   `T.normalizedProductInductionFunctor B`. Here `T` is
   `LocalFieldData.ofInstances F` on
   `AllFieldBZ.LocalFieldPackage.ofField F`.

In degree one the subgroup of first powers is the whole
multiplicative group, so the determinant-power restriction is
the original action on each block and on the Levi. The
coefficient group is trivial. Thus projection identifies the
restricted tensor in the witness with the ordinary tensor
on the product of the linear blocks. This tensor of irreducible
smooth factors is irreducible, and a nonzero map to the
irreducible \(\tau\) identifies the two. The comparison of
normalized induction then identifies the two products.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087.
See §4, pp. 1060–1061 (PDF pp. 20–21), on the degree and
power subgroup, §4.1, pp. 1061–1063 (PDF pp. 21–23), on
the cocycles and covered Levi, (4.8), p. 1066 (PDF p. 26),
and §§5.1–5.2, pp. 1067–1069 (PDF pp. 27–29), on the
normalized parabolic induction and ordered product.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
